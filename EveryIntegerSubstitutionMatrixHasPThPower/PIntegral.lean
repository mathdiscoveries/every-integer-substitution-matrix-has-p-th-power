/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib

set_option autoImplicit false

/-!
# The `p`-integral rationals

`IsPIntegral p q` says `q ∈ ℤ_(p)`, the localization of `ℤ` at the prime `p` inside `ℚ`:
`q = a / b` with `p ∤ b`. For a prime `p` these rationals form a subring, membership is
`0 ≤ padicValRat p q`, and `q ∈ p ℤ_(p)` is written `IsPIntegral p (q / p)`.
-/

@[expose] public noncomputable section

namespace EveryIntegerSubstitutionMatrixHasPThPower

/-- `q ∈ ℤ_(p)`, the localization of `ℤ` at `p` inside `ℚ`: `p` does not divide the reduced
denominator of `q` (equivalently for prime `p`, `q = a / b` with integers `a`, `b` and
`p ∤ b`). -/
def IsPIntegral (p : ℕ) (q : ℚ) : Prop :=
  ¬ (p : ℕ) ∣ q.den

namespace PIntegral

variable {p : ℕ}

private theorem int_prime (hp : p.Prime) : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp

private theorem ne_zero_of_not_dvd {b : ℤ} (hb : ¬ (p : ℤ) ∣ b) : b ≠ 0 := by
  rintro rfl
  exact hb (dvd_zero _)

/-- Membership is coprimality of the reduced denominator with `p`. -/
theorem iff_not_dvd_den (_hp : p.Prime) (q : ℚ) : IsPIntegral p q ↔ ¬ p ∣ q.den :=
  Iff.rfl

/-- For prime `p`, `q ∈ ℤ_(p)` iff `q = a / b` with integers `a`, `b` and `p ∤ b`. -/
theorem iff_exists_div (_hp : p.Prime) (q : ℚ) :
    IsPIntegral p q ↔ ∃ a b : ℤ, ¬ (p : ℤ) ∣ b ∧ q = a / b := by
  constructor
  · intro h
    refine ⟨q.num, q.den, fun h' => h (Int.natCast_dvd_natCast.mp h'), ?_⟩
    exact (Rat.num_div_den q).symm
  · rintro ⟨a, b, hb, rfl⟩ h
    apply hb
    have hden : ((((a : ℚ) / b).den : ℕ) : ℤ) ∣ b := by
      rw [← Rat.divInt_eq_div]
      exact Rat.den_dvd a b
    exact dvd_trans (Int.natCast_dvd_natCast.mpr h) hden

theorem intCast (hp : p.Prime) (z : ℤ) : IsPIntegral p z :=
  (iff_exists_div hp z).mpr ⟨z, 1, (int_prime hp).not_dvd_one, by simp⟩

theorem add (hp : p.Prime) {x y : ℚ} (hx : IsPIntegral p x) (hy : IsPIntegral p y) :
    IsPIntegral p (x + y) := by
  obtain ⟨a, b, hb, rfl⟩ := (iff_exists_div hp x).mp hx
  obtain ⟨c, e, he, rfl⟩ := (iff_exists_div hp y).mp hy
  refine (iff_exists_div hp _).mpr ⟨a * e + c * b, b * e, fun h => ?_, ?_⟩
  · rcases (int_prime hp).dvd_or_dvd h with h | h
    · exact hb h
    · exact he h
  · have hb' : (b : ℚ) ≠ 0 := by exact_mod_cast ne_zero_of_not_dvd hb
    have he' : (e : ℚ) ≠ 0 := by exact_mod_cast ne_zero_of_not_dvd he
    push_cast
    field_simp

theorem mul (hp : p.Prime) {x y : ℚ} (hx : IsPIntegral p x) (hy : IsPIntegral p y) :
    IsPIntegral p (x * y) := by
  obtain ⟨a, b, hb, rfl⟩ := (iff_exists_div hp x).mp hx
  obtain ⟨c, e, he, rfl⟩ := (iff_exists_div hp y).mp hy
  refine (iff_exists_div hp _).mpr ⟨a * c, b * e, fun h => ?_, ?_⟩
  · rcases (int_prime hp).dvd_or_dvd h with h | h
    · exact hb h
    · exact he h
  · push_cast
    rw [div_mul_div_comm]

theorem neg {x : ℚ} (hx : IsPIntegral p x) : IsPIntegral p (-x) := hx

/-- `ℤ_(p)` as a subring of `ℚ`. -/
def subring (hp : p.Prime) : Subring ℚ where
  carrier := {q | IsPIntegral p q}
  mul_mem' := mul hp
  one_mem' := by simpa using intCast hp 1
  add_mem' := add hp
  zero_mem' := by simpa using intCast hp 0
  neg_mem' := neg

theorem mem_subring (hp : p.Prime) {q : ℚ} : q ∈ subring hp ↔ IsPIntegral p q := Iff.rfl

theorem natCast (hp : p.Prime) (k : ℕ) : IsPIntegral p k := by
  simpa using intCast hp k

/-- Membership is a nonnegative `p`-adic valuation. -/
theorem iff_padicValRat (hp : p.Prime) (q : ℚ) : IsPIntegral p q ↔ 0 ≤ padicValRat p q := by
  have : Fact p.Prime := ⟨hp⟩
  rw [iff_not_dvd_den hp, padicValRat_def]
  by_cases hq : q = 0
  · subst hq
    simp [hp.ne_one]
  constructor
  · intro h
    rw [padicValNat.eq_zero_of_not_dvd h]
    simp
  · intro h hd
    have hnum : ¬ (p : ℤ) ∣ q.num := by
      intro hn
      have h1 : p ∣ q.num.natAbs := Int.natCast_dvd.mp hn
      have hcop : Nat.Coprime p q.den := Nat.Coprime.coprime_dvd_left h1 q.reduced
      exact (Nat.Prime.coprime_iff_not_dvd hp).mp hcop hd
    have hv : padicValInt p q.num = 0 := padicValInt.eq_zero_of_not_dvd hnum
    have hd' : 1 ≤ padicValNat p q.den := one_le_padicValNat_of_dvd q.den_nz hd
    rw [hv] at h
    omega

/-- A `p`-integral rational has nonnegative valuation. -/
theorem padicValRat_nonneg (hp : p.Prime) {q : ℚ} (h : IsPIntegral p q) : 0 ≤ padicValRat p q :=
  (iff_padicValRat hp q).mp h

/-- If `p q` is `p`-integral and `q` is not, then `ν_p(q) = -1`. -/
theorem padicValRat_eq_neg_one (hp : p.Prime) {q : ℚ} (h1 : IsPIntegral p (p * q))
    (h2 : ¬ IsPIntegral p q) : padicValRat p q = -1 := by
  have : Fact p.Prime := ⟨hp⟩
  have hq : q ≠ 0 := by
    rintro rfl
    exact h2 (by simpa using intCast hp 0)
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hmul := padicValRat.mul (p := p) hp0 hq
  rw [padicValRat.self hp.one_lt] at hmul
  have hle := padicValRat_nonneg hp h1
  have hlt : padicValRat p q < 0 := by
    by_contra hc
    exact h2 ((iff_padicValRat hp q).mpr (not_lt.mp hc))
  omega

/-- An integer that is `p`-integral after division by `p` is divisible by `p`. -/
theorem int_dvd (hp : p.Prime) (z : ℤ) (h : IsPIntegral p ((z : ℚ) / p)) : (p : ℤ) ∣ z := by
  obtain ⟨a, b, hb, he⟩ := (iff_exists_div hp _).mp h
  have hb0 : (b : ℚ) ≠ 0 := by exact_mod_cast ne_zero_of_not_dvd hb
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hq : (z : ℚ) * b = p * a := by
    field_simp at he
    linear_combination he
  have hz : z * b = p * a := by exact_mod_cast hq
  have hdvd : (p : ℤ) ∣ z * b := ⟨a, hz⟩
  rcases (int_prime hp).dvd_or_dvd hdvd with h | h
  · exact h
  · exact absurd h hb

/-- `p^k / n ∈ p ℤ_(p)` once `ν_p(n) < k`. -/
theorem pow_div_mem (hp : p.Prime) {k n : ℕ} (hn : n ≠ 0) (hv : padicValNat p n < k) :
    IsPIntegral p ((p : ℚ) ^ k / n / p) := by
  have : Fact p.Prime := ⟨hp⟩
  set e := padicValNat p n with he
  obtain ⟨u, hu⟩ := pow_padicValNat_dvd (p := p) (n := n)
  have hu_ndvd : ¬ p ∣ u := by
    rintro ⟨w, rfl⟩
    apply pow_succ_padicValNat_not_dvd (p := p) hn
    exact ⟨w, by calc n = p ^ padicValNat p n * (p * w) := hu
      _ = p ^ (padicValNat p n + 1) * w := by rw [pow_succ]; ring⟩
  refine (iff_exists_div hp _).mpr ⟨(p : ℤ) ^ (k - 1 - e), u, fun h => hu_ndvd (Int.natCast_dvd_natCast.mp h), ?_⟩
  have hu0 : u ≠ 0 := by
    rintro rfl
    exact hn (by simpa using hu)
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hu0' : (u : ℚ) ≠ 0 := by exact_mod_cast hu0
  have hnq : (n : ℚ) = (p : ℚ) ^ e * u := by rw [hu]; push_cast; ring
  have hk : k = (k - 1 - e) + e + 1 := by omega
  rw [hnq]
  push_cast
  field_simp
  conv_lhs => rw [hk]
  ring

/-- `p^k / k! ∈ p ℤ_(p)` for `k ≥ 1`. -/
theorem pow_div_factorial (hp : p.Prime) {k : ℕ} (hk : 1 ≤ k) :
    IsPIntegral p ((p : ℚ) ^ k / (k.factorial : ℕ) / p) := by
  have : Fact p.Prime := ⟨hp⟩
  exact pow_div_mem hp (Nat.factorial_ne_zero k)
    (padicValNat_factorial_lt_of_ne_zero p (by omega))

/-- `p^k / k ∈ p ℤ_(p)` for `k ≥ 1`. -/
theorem pow_div_self (hp : p.Prime) {k : ℕ} (hk : 1 ≤ k) :
    IsPIntegral p ((p : ℚ) ^ k / (k : ℕ) / p) := by
  have : Fact p.Prime := ⟨hp⟩
  apply pow_div_mem hp (by omega)
  have hle : p ^ padicValNat p k ≤ k := Nat.le_of_dvd (by omega) pow_padicValNat_dvd
  exact lt_of_lt_of_le (Nat.lt_pow_self hp.one_lt) hle

/-- Every entry of a power of a matrix with entries in a subring lies in the subring. -/
theorem matrix_pow_mem {n : ℕ} (S : Subring ℚ) (M : Matrix (Fin n) (Fin n) ℚ)
    (h : ∀ i j, M i j ∈ S) (k : ℕ) (i j : Fin n) : (M ^ k) i j ∈ S := by
  let M' : Matrix (Fin n) (Fin n) S := fun i j => ⟨M i j, h i j⟩
  have hM : M = M'.map S.subtype := by
    ext i j
    rfl
  rw [hM, ← Matrix.map_pow]
  exact ((M' ^ k) i j).2

end PIntegral

end EveryIntegerSubstitutionMatrixHasPThPower
