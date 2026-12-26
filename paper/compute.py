"""Hermetic exact computation of every computed number in the manuscript.

Integer and rational arithmetic only. Matrices are built from the Bell
recurrence on the block of the first label (the Lean definition
`partialBell`), raised to the p-th power modulo p, and compared with the
identity; the Stirling iterative logarithm is solved from its defining
recursion. Lean and reference counts are read from the declared inputs
`trust-boundary.json`, `fidelity-audit.json` and `references-checked.md`.
Nothing is read from the manuscript.

Input parameters (window sizes and archived-run settings) are emitted with
`note='input_param:...'`; every other emitted value is computed here.
"""

# Standard Library
from fractions import Fraction
from functools import lru_cache
import json
from math import comb, factorial
from pathlib import Path

# First Party
from ouropen_emit import Emitter

TABLE_PRIMES = 6  # Table 1 lists the first six primes
LARGE_PRIMES = 2  # the next two primes are replayed without being tabulated


def is_prime(n):
    return n > 1 and all(n % q for q in range(2, int(n ** 0.5) + 1))


def first_primes(count):
    out, n = [], 1
    while len(out) < count:
        n += 1
        if is_prime(n):
            out.append(n)
    return out


def primes_between(lo, hi):
    return [n for n in range(lo, hi + 1) if is_prime(n)]


def threshold(p):
    """d = C(p, 2) + 2."""
    return comb(p, 2) + 2


def york_threshold(p):
    """York's m = 1 ordinary-basis threshold z_1 = p + 2 (odd p)."""
    return p + 2


SEQUENCES = {
    'stirling': lambda k: 1,
    'alternating': lambda k: (-1) ** k,
    'identity': lambda k: k,
}


def bell_block(name, n, p):
    """J_n modulo p for x_1 = 1 and x_k = a_k (recurrence on the first label)."""
    a = SEQUENCES[name]
    x = [0, 1] + [a(k) % p for k in range(2, n + 1)]
    binom = [[comb(i, k) % p for k in range(i + 1)] for i in range(n)]
    out = [[0] * n for _ in range(n)]
    out[0][0] = 1
    for i in range(n - 1):
        # out[i - k][j] vanishes unless j <= i - k, so k runs to i - j.
        for j in range(i + 1):
            out[i + 1][j + 1] = sum(
                binom[i][k] * x[k + 1] * out[i - k][j]
                for k in range(i - j + 1)
            ) % p
    return out


def mul(a, b, p):
    """a b modulo p for lower triangular a and b."""
    out = []
    for i, row in enumerate(a):
        acc = [0] * len(row)
        for k in range(i + 1):
            x = row[k]
            if x:
                acc[:k + 1] = [u + x * w for u, w in zip(acc, b[k][:k + 1])]
        out.append([v % p for v in acc])
    return out


def power(a, e, p):
    out = None
    while e:
        if e & 1:
            out = a if out is None else mul(out, a, p)
        e >>= 1
        if e:
            a = mul(a, a, p)
    return out


@lru_cache(maxsize=None)
def off_identity(name, p):
    """{(i, j): residue} for the entries of J_{d+1}^p (mod p) off the identity."""
    n = threshold(p) + 1
    pw = power(bell_block(name, n, p), p, p)
    return {
        (i, j): v
        for i, row in enumerate(pw)
        for j, v in enumerate(row)
        if v != (i == j)
    }


def corner(name, p):
    """Residue at (d, 1), after checking it is the only possible off entry."""
    d = threshold(p)
    off = off_identity(name, p)
    assert set(off) <= {(d, 1)}, (name, p, off)
    return off.get((d, 1), 0)


def corner_formula(p, a2, ap):
    """h! (-1/2)^h a_2^(h+1) a_p^h mod p (Theorem 4); a_2 mod 2 at p = 2."""
    if p == 2:
        return a2 % 2
    h = (p - 1) // 2
    half = pow(2, -1, p)
    return (
        factorial(h) * pow(-half, h, p) * pow(a2, h + 1, p) * pow(ap, h, p)
    ) % p


@lru_cache(maxsize=None)
def stirling_log(upto):
    """v_2..v_upto of itlog(e^x - 1) from sum_m (S(n,m) - C(n,m)) v_m = 0."""
    top = upto + 1
    s = [[0] * (top + 1) for _ in range(top + 1)]
    s[0][0] = 1
    for n in range(1, top + 1):
        for k in range(1, n + 1):
            s[n][k] = k * s[n - 1][k] + s[n - 1][k - 1]
    v = {2: Fraction(1)}
    for n in range(4, top + 1):
        rest = sum((s[n][m] - comb(n, m)) * v[m] for m in range(2, n - 1))
        v[n - 1] = -rest / (s[n][n - 1] - comb(n, n - 1))
    return v


def valuation(x, p):
    num, den = abs(x.numerator), x.denominator
    out = 0
    while den % p == 0:
        den //= p
        out -= 1
    while num % p == 0:
        num //= p
        out += 1
    return out


def first_denominator(p):
    """Least m with nu_p(v_m) < 0, checked to equal -1 there."""
    d = threshold(p)
    v = stirling_log(d)
    m = min(m for m in range(2, d + 1) if valuation(v[m], p) < 0)
    assert valuation(v[m], p) == -1
    return m


def frac_tex(x):
    sign = '-' if x < 0 else ''
    x = abs(x)
    if x.denominator == 1:
        return f'{sign}{x.numerator}'
    return f'{sign}{x.numerator}/{x.denominator}'


def python_box():
    """The Section 1 Python box, line for line (checked against the .tex)."""
    from math import comb; p = 5; d = comb(p, 2) + 2; n = d + 1   # d = C(p, 2) + 2
    S = [[1] + [0] * d] + [[0] * n for _ in range(d)]             # S[i][j] = S(i, j), rows 0..d
    for i in range(1, n):
        for j in range(1, n):
            S[i][j] = j * S[i - 1][j] + S[i - 1][j - 1]
    P = S
    for _ in range(p - 1):                                        # P = S_{d+1}^p over the integers
        P = [[sum(map(int.__mul__, row, col)) for col in zip(*S)] for row in P]
    off = {(i, j): v % p for i, r in enumerate(P) for j, v in enumerate(r) if v % p != (i == j)}
    assert off == {(d, 1): 3}                                     # 3 = 2! (-1/2)^2 mod 5 (h = 2)
    return p, d, n, off


HERE = Path(__file__).resolve().parent


def read_json(name):
    return json.loads((HERE / name).read_text(encoding='utf-8'))


def lean_counts():
    """Lean tiers per scope and signed cross-family exact fidelity verdicts."""
    tb = read_json('trust-boundary.json')
    fa = read_json('fidelity-audit.json')
    claims = tb['claims']
    lean = {'lean_kernel'}

    def share(rows):
        return sum(c['tier'] in lean for c in rows), len(rows)

    main = share([c for c in claims if c['in_main']])
    abstract = share([c for c in claims if c['in_abstract']])
    total = share(claims)
    signed = 0
    for row in fa['claims']:
        aud = (row.get('auditor') or {}).get('model_family', '').strip().lower()
        frm = (row.get('formalizer') or {}).get('model_family', '').strip().lower()
        cross_or_public = (not aud and not frm) or (aud and frm and aud != frm)
        if row['verdict'] == 'exact' and cross_or_public:
            signed += 1
    return main, abstract, total, signed, len(fa['claims'])


def ref_counts():
    """(total, read in full, not read in full) from references-checked.md."""
    text = (HERE / 'references-checked.md').read_text(encoding='utf-8')
    depths = []
    for line in text.splitlines():
        if line.startswith('| `'):
            cols = [c.strip() for c in line.strip('|').split('|')]
            depths.append(cols[3].lower())
    full = sum(dep == 'full text' for dep in depths)
    return len(depths), full, len(depths) - full


def main():
    e = Emitter()

    # Python box (Section 1): S_{d+1}^p at p = 5 has one off-identity entry.
    p5, d5, n5, off5 = python_box()
    e.check(
        'box_matches_theorem4',
        off5 == {(d5, 1): corner_formula(p5, 1, 1)},
    )
    e.emit('box_n', n5, note='size d+1 of the Stirling block in the box')
    e.emit('box_d', d5, note='threshold d at p = 5 (row of the corner)')

    # Table 1: exact replay at the first TABLE_PRIMES primes.
    primes = first_primes(TABLE_PRIMES + LARGE_PRIMES)
    table, large = primes[:TABLE_PRIMES], primes[TABLE_PRIMES:]
    rows = []
    for p in table:
        d = threshold(p)
        st, alt = corner('stirling', p), corner('alternating', p)
        e.check(f'stirling_corner_p{p}', st == corner_formula(p, 1, 1) != 0)
        e.check(
            f'alternating_corner_p{p}',
            alt == corner_formula(p, 1, (-1) ** p) != 0,
        )
        ident = len(off_identity('identity', p))
        e.check(f'identity_sequence_p{p}', ident == 0)
        first = first_denominator(p)
        e.check(f'first_pole_p{p}', first == d)
        rows.append(
            f'${p}$ & ${d}$ & ${st}$ & ${alt}$ & ${ident}$ & ${first}$ \\\\'
        )
    e.emit_table('replay_rows', '\n'.join(rows))
    e.emit('replay_p_max', table[-1], note='largest prime in Table 1')

    # The next primes, replayed for all three sequences but not tabulated.
    for p in large:
        e.check(
            f'stirling_corner_p{p}',
            corner('stirling', p) == corner_formula(p, 1, 1) != 0,
        )
        e.check(
            f'alternating_corner_p{p}',
            corner('alternating', p) == corner_formula(p, 1, -1) != 0,
        )
        e.check(f'identity_sequence_p{p}', not off_identity('identity', p))
    e.emit('n_sequences', len(SEQUENCES), note='sequences replayed')
    e.emit('large_p1', large[0], note='first prime replayed beyond Table 1')
    e.emit('large_d1', threshold(large[0]), note='its threshold d')
    e.emit('large_p2', large[1], note='second prime replayed beyond Table 1')
    e.emit('large_d2', threshold(large[1]), note='its threshold d')

    # Stirling iterative logarithm (Corollary 21) and Koszul numbers.
    v = stirling_log(threshold(p5))
    series = Fraction(0)
    e.check('v2_is_one', v[2] == 1)
    terms = []
    for m in (2, 3, 4):
        c = v[m] / factorial(m)
        terms.append((m, c))
        series += c
    e.check('series_signs', [c > 0 for _, c in terms] == [True, False, True])
    e.check(
        'series_unit_numerators',
        all(abs(c).numerator == 1 for _, c in terms),
    )
    tex = ''
    for m, c in terms:
        sgn = '-' if c < 0 else ('+' if tex else '')
        tex += f'{sgn}x^{m}/{abs(c).denominator}'
    e.emit(
        'iterlog_series',
        str(series),
        tex=tex,
        note='first three terms of itlog(e^x - 1), x^m/m! basis',
    )
    e.emit('iterlog_v3', str(v[3]), tex=frac_tex(v[3]), note='v_3')
    e.emit('iterlog_v4', str(v[4]), tex=frac_tex(v[4]), note='v_4')
    k_last = threshold(p5) - 1
    e.emit('koszul_k_last_index', k_last, note='K_n = v_{n+1}; n = d(5) - 1')
    e.emit(
        'koszul_k_last',
        str(v[k_last + 1]),
        tex=frac_tex(v[k_last + 1]),
        note='K at index d(5) - 1, i.e. v_{d(5)}',
    )
    den = v[threshold(p5)].denominator
    e.check(
        'koszul_pole_at_5',
        den % p5 == 0 and first_denominator(p5) == threshold(p5),
    )
    e.emit('koszul_den', den, note='denominator of v_{d(5)}')
    e.emit('koszul_k1', str(v[2]), tex=frac_tex(v[2]), note='K_1 = v_2')
    e.emit('koszul_k2', str(v[3]), tex=frac_tex(v[3]), note='K_2 = v_3')
    e.emit('koszul_k3', str(v[4]), tex=frac_tex(v[4]), note='K_3 = v_4')

    # Figure 2: pole onset window and the Hurwitz-vs-ordinary comparison.
    m_max = e.emit('fig_m_max', 25, note='input_param:Figure 2(a) window')
    p_max = e.emit('fig_p_max', 31, note='input_param:Figure 2(b) window')
    small = first_primes(4)
    v_top = stirling_log(m_max)
    for p in small:
        d = threshold(p)
        e.check(
            f'pole_profile_p{p}',
            all(valuation(v_top[m], p) >= 0 for m in range(2, d))
            and valuation(v_top[d], p) == -1,
        )
    e.emit(
        'fig_d_list',
        ','.join(str(threshold(p)) for p in small),
        tex=','.join(str(threshold(p)) for p in small),
        note='thresholds d at the first four primes',
    )
    odd = primes_between(3, p_max)
    e.check('york_coincide_at_3', threshold(odd[0]) == york_threshold(odd[0]))
    e.check(
        'york_strict_after_3',
        all(threshold(q) > york_threshold(q) for q in odd[1:]),
    )
    e.emit('york_d_pmax', threshold(odd[-1]), note='Hurwitz d at p_max')
    e.emit('york_z_pmax', york_threshold(odd[-1]), note='York z_1 at p_max')

    # Archived independent checks: sizes recomputed from their definitions.
    sweep_bound = e.emit(
        'sweep_bound',
        331,
        note='input_param:archived Stirling sweep bound',
    )
    e.emit(
        'sweep_primes',
        len(primes_between(2, sweep_bound)),
        note='primes up to the sweep bound',
    )
    census = 0
    for p in first_primes(3):
        d = threshold(p)
        # Full residue tuples a_2..a_d at p = 2, 3; at p = 5 a single jump
        # of a path to row d is at most d - p, so a_2..a_{d-p+1} suffice.
        top = d if p < 5 else d - p + 1
        census += p ** (top - 1)
    e.emit(
        'census_total',
        census,
        note='residue assignments in the archived p = 2, 3, 5 census',
    )
    per_prime = e.emit(
        'samples_per_prime',
        24,
        auxiliary=True,
        note='input_param:archived samples per prime',
    )
    sample_hi = e.emit(
        'sample_hi',
        47,
        note='input_param:archived largest sampled prime',
    )
    sampled = primes_between(7, sample_hi)
    e.emit(
        'sampled_total',
        per_prime * len(sampled),
        note='archived sampled sequences',
    )

    # Lean coverage and reference counts (abstract and Section 6).
    main_s, abs_s, tot_s, signed, n_fid = lean_counts()
    e.check('lean_all_main', main_s[0] == main_s[1])
    e.check('lean_all_abstract', abs_s[0] == abs_s[1])
    e.check('lean_all_claims', tot_s[0] == tot_s[1] == n_fid)
    e.check('fidelity_all_signed', signed == n_fid)
    e.emit('lean_main', main_s[0], note='main results in pure-kernel Lean')
    e.emit('lean_abstract', abs_s[0], note='abstract claims in Lean')
    e.emit('lean_total', tot_s[0], note='numbered statements in Lean')
    e.emit(
        'fidelity_signed',
        signed,
        auxiliary=True,
        note='exact verdicts signed by a cross-family auditor',
    )
    n_refs, n_full, n_unread = ref_counts()
    e.emit('refs_total', n_refs, note='references in the bibliography')
    e.emit('refs_full', n_full, note='references read in full text')
    e.emit(
        'refs_unread',
        n_unread,
        note='historical references consulted via metadata and abstracts only',
    )
    e.save()


if __name__ == '__main__':
    main()
