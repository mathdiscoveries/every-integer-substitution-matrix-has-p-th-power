/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib
public import EveryIntegerSubstitutionMatrixHasPThPower.BellBoundary
public import EveryIntegerSubstitutionMatrixHasPThPower.BellComposition
public import EveryIntegerSubstitutionMatrixHasPThPower.JetLift
public import EveryIntegerSubstitutionMatrixHasPThPower.PrimeFive
public import EveryIntegerSubstitutionMatrixHasPThPower.PrimeThree
public import EveryIntegerSubstitutionMatrixHasPThPower.PrimeTwo
public import EveryIntegerSubstitutionMatrixHasPThPower.StirlingBell
public import EveryIntegerSubstitutionMatrixHasPThPower.JuliaPadic
public import EveryIntegerSubstitutionMatrixHasPThPower.StirlingLog

/-!
# Every integer substitution matrix has p-th power I mod p up to size C(p,2)+2, and one size further iff p | a_2 a_p (`EveryIntegerSubstitutionMatrixHasPThPower`)

Core definitions and pure-kernel theorems for `every-integer-substitution-matrix-has-p-th-power`
(claims C0 to C6). The public theorem statements match `Challenge.lean` (`comparator.json`),
and the proofs import the same Bell and Stirling definitions used by the component theorems.

Notation: `p` is a prime and `d = p.choose 2 + 2` (= p(p-1)/2 + 2). For integers
`a 2, a 3, …` (and `a_1 = 1`), `partialBell a i j` is the partial Bell polynomial
`B_{i,j}(1, a 2, a 3, …)`, and `substMatrix a n` is its leading `n × n` block
(rows and columns `0, …, n-1`). `stirlingMatrix n` is the leading `n × n` block of
Mathlib's `Nat.stirlingSecond`, defined independently of `partialBell`.

Generated and checked by AI systems.
-/

@[expose] public section

namespace EveryIntegerSubstitutionMatrixHasPThPower

/-- **C2 (B), shape.** For every prime `p`, `J_{d+1} ^ p ≡ I_{d+1} (mod p)` at every
entry except row `d`, column `1`. -/
theorem substMatrix_succ_pow_prime_off_corner (p : ℕ) (hp : p.Prime) (a : ℕ → ℤ)
    (i j : Fin (p.choose 2 + 2 + 1))
    (hij : ¬ (i = Fin.last (p.choose 2 + 2) ∧ (j : ℕ) = 1)) :
    (substMatrix a (p.choose 2 + 2 + 1) ^ p).map (Int.cast : ℤ → ZMod p) i j =
      (1 : Matrix (Fin (p.choose 2 + 2 + 1)) (Fin (p.choose 2 + 2 + 1)) (ZMod p)) i j := by
  rcases hp.eq_two_or_odd' with rfl | hodd
  · suffices off : ∀ (u v : Fin 4), ¬ (u = Fin.last 3 ∧ (v : ℕ) = 1) →
        (substMatrix a 4 ^ 2).map (Int.cast : ℤ → ZMod 2) u v =
        (1 : Matrix (Fin 4) (Fin 4) (ZMod 2)) u v by
      exact off i j hij
    intro i j hij
    rw [PrimeTwo.leading_four]
    fin_cases i <;> fin_cases j <;> first | rfl | exact (hij ⟨rfl, rfl⟩).elim
  · obtain ⟨h,ph⟩ := hodd
    let d := p.choose 2 + 2
    have one : 1<d := by dsimp [d]; omega
    have size : d<p^2 := by
      simpa only [d,pow_two,Nat.succ_le_iff] using corner_size_le_prime_square p hp
    have dim : d≤h*p+2 := (odd_corner_index p h ph).le
    obtain ⟨q,v,hq,v₀,v₁,flow⟩ := substMatrix_cleared_exponential p h d hp ph dim size one a
    have leading := substMatrix_pow_of_cleared_exponential p h d q hp ph dim size hq a v v₀ v₁ flow
    apply substMatrix_pow_off_corner_of_column a p d p hp.pos one ?_ i j hij
    intro u off before
    exact column_zero_of_leading_identity p d a one leading u before off

/-- **C3 (B'), odd `p`.** For every odd prime `p = 2h + 1` and every integer sequence,
`(J^p)(d, 1) ≡ h! · (-1/2)^h · a_2^(h+1) · a_p^h (mod p)`. Row `d` is `Fin.last d`;
column `1` is any `j` with `(j : ℕ) = 1`. -/
theorem substMatrix_succ_pow_prime_corner_odd (p h : ℕ) (hp : p.Prime) (hph : p = 2 * h + 1)
    (a : ℕ → ℤ) (j : Fin (p.choose 2 + 2 + 1)) (hj : (j : ℕ) = 1) :
    (substMatrix a (p.choose 2 + 2 + 1) ^ p).map (Int.cast : ℤ → ZMod p)
        (Fin.last (p.choose 2 + 2)) j =
      (h.factorial : ZMod p) * (-(2 : ZMod p)⁻¹) ^ h * (a 2 : ZMod p) ^ (h + 1) *
        (a p : ZMod p) ^ h := by
  exact odd_corner_entry p h hp hph a j hj

/-- **C1 (A).** For every prime `p` and every integer sequence,
`J_d ^ p ≡ I_d (mod p)` with `d = C(p,2) + 2`. -/
theorem substMatrix_pow_prime_eq_one (p : ℕ) (hp : p.Prime) (a : ℕ → ℤ) :
    (substMatrix a (p.choose 2 + 2) ^ p).map (Int.cast : ℤ → ZMod p) = 1 := by
  apply lower_block_of_last_row
  intro i j hi
  exact substMatrix_succ_pow_prime_off_corner p hp a i j (fun bad => hi bad.1)

/-- **C2 (B).** For every prime `p` and every integer sequence,
`J_{d+1} ^ p ≡ I_{d+1} (mod p)` if and only if `p ∣ a_2 · a_p`. -/
theorem substMatrix_succ_pow_prime_eq_one_iff (p : ℕ) (hp : p.Prime) (a : ℕ → ℤ) :
    (substMatrix a (p.choose 2 + 2 + 1) ^ p).map (Int.cast : ℤ → ZMod p) = 1 ↔
      (p : ℤ) ∣ a 2 * a p := by
  rcases hp.eq_two_or_odd' with rfl | ⟨h, hh⟩
  · exact PrimeTwo.leading_four_eq_one_iff a
  · let c : Fin (p.choose 2 + 2 + 1) := ⟨1, by omega⟩
    have hr : Fin.last (p.choose 2 + 2) ≠ c := by
      intro e
      have he := congrArg Fin.val e
      change p.choose 2 + 2 = 1 at he
      omega
    apply odd_identity_iff_dvd_of_corner hp hh (a 2) (a p) _ _ c hr
    · intro i j hij
      apply substMatrix_succ_pow_prime_off_corner p hp a i j
      exact fun e => hij ⟨e.1, Fin.ext e.2⟩
    · exact substMatrix_succ_pow_prime_corner_odd p h hp hh a c rfl

/-- **C3 (B'), `p = 2`, over `ℤ`.** `(J^2)(3, 1) = 2 a_3 + 3 a_2^2`. -/
theorem substMatrix_four_sq_corner (a : ℕ → ℤ) (j : Fin 4) (hj : (j : ℕ) = 1) :
    (substMatrix a 4 ^ 2) (Fin.last 3) j = 2 * a 3 + 3 * a 2 ^ 2 := by
  obtain rfl : j = 1 := Fin.ext hj
  exact PrimeTwo.entry_integer a

/-- **C3 (B'), `p = 2`, mod 2.** `(J^2)(3, 1) ≡ a_2 (mod 2)`. -/
theorem substMatrix_four_sq_corner_mod_two (a : ℕ → ℤ) (j : Fin 4) (hj : (j : ℕ) = 1) :
    (substMatrix a 4 ^ 2).map (Int.cast : ℤ → ZMod 2) (Fin.last 3) j = (a 2 : ZMod 2) := by
  obtain rfl : j = 1 := Fin.ext hj
  exact PrimeTwo.entry_mod_two a

/-- **C5 (Stirling matrix).** For every prime `p` and every `n ≥ 1`,
`S_n ^ p ≡ I_n (mod p)` if and only if `n ≤ d = C(p,2) + 2`. -/
theorem stirlingMatrix_pow_prime_eq_one_iff (p : ℕ) (hp : p.Prime) (n : ℕ) (hn : 1 ≤ n) :
    (stirlingMatrix n ^ p).map (Nat.cast : ℕ → ZMod p) = 1 ↔ n ≤ p.choose 2 + 2 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  exact stirling_cutoff_of_substitution hp (substMatrix_pow_prime_eq_one p hp (fun _ => 1))
    (substMatrix_succ_pow_prime_eq_one_iff p hp (fun _ => 1)) (m + 1)

/-- **C5 (order, `3 ≤ n ≤ d`).** The multiplicative order of `S_n` modulo `p` is
exactly `p` for `3 ≤ n ≤ d`. -/
theorem orderOf_stirlingMatrix (p : ℕ) (hp : p.Prime) (n : ℕ) (h3 : 3 ≤ n)
    (hn : n ≤ p.choose 2 + 2) :
    orderOf ((stirlingMatrix n).map (Nat.cast : ℕ → ZMod p)) = p := by
  exact (StirlingSmall.order_eq_prime_iff_pow p n hp h3).mpr
    ((stirlingMatrix_pow_prime_eq_one_iff p hp n (by omega)).mpr hn)

/-- **C5 (order, `n ∈ {1, 2}`).** The multiplicative order of `S_n` modulo `p` is `1`
for `n = 1, 2`. -/
theorem orderOf_stirlingMatrix_of_le_two (p : ℕ) (hp : p.Prime) (n : ℕ) (hn1 : 1 ≤ n)
    (hn2 : n ≤ 2) :
    orderOf ((stirlingMatrix n).map (Nat.cast : ℕ → ZMod p)) = 1 := by
  -- The component proves the same conclusion for every modulus.
  exact Function.const p.Prime (StirlingSmall.small_order p n hn1 hn2) hp

/-- **C5 (corner, odd `p`).** For an odd prime `p = 2h + 1`,
`(S^p)(d, 1) ≡ h! · (-1/2)^h ≢ 0 (mod p)`. -/
theorem stirlingMatrix_succ_pow_prime_corner_odd (p h : ℕ) (hp : p.Prime)
    (hph : p = 2 * h + 1) (j : Fin (p.choose 2 + 2 + 1)) (hj : (j : ℕ) = 1) :
    (stirlingMatrix (p.choose 2 + 2 + 1) ^ p).map (Nat.cast : ℕ → ZMod p)
          (Fin.last (p.choose 2 + 2)) j =
        (h.factorial : ZMod p) * (-(2 : ZMod p)⁻¹) ^ h ∧
      (stirlingMatrix (p.choose 2 + 2 + 1) ^ p).map (Nat.cast : ℕ → ZMod p)
          (Fin.last (p.choose 2 + 2)) j ≠ 0 := by
  have e := substMatrix_succ_pow_prime_corner_odd p h hp hph (fun _ => 1) j hj
  rw [substMatrix_ones_pow_mod] at e
  simp only [Int.cast_one, one_pow, mul_one] at e
  exact ⟨e, e.trans_ne (StirlingSmall.odd_scalar_ne_zero p h hp hph)⟩

/-- **C5 (corner, `p = 2`).** `(S^2)(3, 1) ≡ 1 (mod 2)`. -/
theorem stirlingMatrix_four_sq_corner_mod_two (j : Fin 4) (hj : (j : ℕ) = 1) :
    (stirlingMatrix 4 ^ 2).map (Nat.cast : ℕ → ZMod 2) (Fin.last 3) j = 1 := by
  exact StirlingSmall.square_corner j hj

/-- **C0 (Lemma 8).** For every prime `p`, every `n ≥ 1`, every lower unitriangular
`U ∈ M_n(ℤ)` and every `m ≥ 0`: `U ^ (p^(m+1)) ≡ I_n (mod p)` if and only if every entry of
`p^m log U` lies in `ℤ_(p)`. -/
theorem unitriangular_pow_eq_one_iff_matrixLog (p : ℕ) (hp : p.Prime) (n : ℕ) (hn : 1 ≤ n)
    (U : Matrix (Fin n) (Fin n) ℤ) (hupper : ∀ i j : Fin n, i < j → U i j = 0)
    (hdiag : ∀ i : Fin n, U i i = 1) (m : ℕ) :
    (U ^ p ^ (m + 1)).map (Int.cast : ℤ → ZMod p) = 1 ↔
      ∀ i j : Fin n, IsPIntegral p ((p : ℚ) ^ m * matrixLog U i j) := by
  clear hn
  exact MatrixLog.criterion p hp n U hupper hdiag m

/-- **C4 (Corollary 9).** For every prime `p` and every integer sequence, `f` has exactly one
Julia series `v = ∑ v_m x^m / m!`, and with `d = C(p,2) + 2`:
(a) `v_m ∈ ℤ_(p)` for `2 ≤ m ≤ d - 1`;
(b) `p v_d ∈ ℤ_(p)` and `p v_d ≡ (J^p)(d, 1) (mod p ℤ_(p))`;
(c) `v_d ∈ ℤ_(p)` if and only if `p ∣ a_2 a_p`, and otherwise `ν_p(v_d) = -1`. -/
theorem juliaSeries_coeff_padic (p : ℕ) (hp : p.Prime) (a : ℕ → ℤ) :
    (∃! v : PowerSeries ℚ, IsJuliaSeries (substSeries a) v) ∧
      ∀ v : PowerSeries ℚ, IsJuliaSeries (substSeries a) v →
        (∀ m : ℕ, 2 ≤ m → m < p.choose 2 + 2 → IsPIntegral p (dividedCoeff v m)) ∧
        IsPIntegral p (p * dividedCoeff v (p.choose 2 + 2)) ∧
        IsPIntegral p ((p * dividedCoeff v (p.choose 2 + 2) -
          ((substMatrix a (p.choose 2 + 2 + 1) ^ p) (Fin.last (p.choose 2 + 2)) 1 : ℤ)) / p) ∧
        (IsPIntegral p (dividedCoeff v (p.choose 2 + 2)) ↔ (p : ℤ) ∣ a 2 * a p) ∧
        (¬ (p : ℤ) ∣ a 2 * a p → padicValRat p (dividedCoeff v (p.choose 2 + 2)) = -1) := by
  refine ⟨JuliaSeries.julia_existsUnique a, fun v hv => ?_⟩
  have hC2 := substMatrix_succ_pow_prime_off_corner p hp a
  obtain ⟨hA, hB1, hB2⟩ := JuliaPadic.julia_padic hp a v hv (p.choose 2)
    (substMatrix_pow_prime_eq_one p hp a) hC2
  have hone : (1 : Fin (p.choose 2 + 2 + 1)) = ⟨1, by omega⟩ :=
    Fin.ext (Nat.mod_eq_of_lt (show (1 : ℕ) < p.choose 2 + 2 + 1 by omega))
  rw [hone]
  have hdvd := (JuliaPadic.identity_iff_corner_dvd hp a (p.choose 2) hC2).symm.trans
    (substMatrix_succ_pow_prime_eq_one_iff p hp a)
  obtain ⟨hc1, hc2⟩ := JuliaPadic.integral_iff_dvd hp hB1 hB2
  exact ⟨hA, hB1, hB2, hc1.trans hdvd, fun h => hc2 fun h' => h (hdvd.mp h')⟩

/-- **C6 (Corollary 11).** There is exactly one `v ∈ x²ℚ⟦x⟧` with `v(e^x - 1) = e^x v(x)`
(Mathlib's `PowerSeries.subst`) and `v_2 = 1`. Every such `v` is the Julia series of
`e^x - 1`, begins `x²/2 - x³/12 + x⁴/48`, and for every prime `p`, with `d = C(p,2) + 2`,
satisfies `min {m ≥ 2 : ν_p(v_m) < 0} = d` and `ν_p(v_d) = -1`. -/
theorem stirling_iterativeLog_padic (p : ℕ) (hp : p.Prime) :
    (∃! v : PowerSeries ℚ, PowerSeries.coeff 0 v = 0 ∧ PowerSeries.coeff 1 v = 0 ∧
        PowerSeries.subst (PowerSeries.exp ℚ - 1) v = PowerSeries.exp ℚ * v ∧
          dividedCoeff v 2 = 1) ∧
      ∀ v : PowerSeries ℚ, PowerSeries.coeff 0 v = 0 → PowerSeries.coeff 1 v = 0 →
        PowerSeries.subst (PowerSeries.exp ℚ - 1) v = PowerSeries.exp ℚ * v →
          dividedCoeff v 2 = 1 →
        IsJuliaSeries (PowerSeries.exp ℚ - 1) v ∧
          PowerSeries.coeff 2 v = 1 / 2 ∧ PowerSeries.coeff 3 v = -1 / 12 ∧
          PowerSeries.coeff 4 v = 1 / 48 ∧
          IsLeast {m : ℕ | 2 ≤ m ∧ padicValRat p (dividedCoeff v m) < 0} (p.choose 2 + 2) ∧
          padicValRat p (dividedCoeff v (p.choose 2 + 2)) = -1 := by
  refine ⟨StirlingLog.stirling_existsUnique, fun v v₀ v₁ hfe hv2 => ?_⟩
  have hjul := StirlingLog.stirling_is_julia v₀ v₁ hfe hv2
  obtain ⟨c2, c3, c4⟩ := StirlingLog.leading v₀ v₁ ((StirlingLog.fe_iff v).mp hfe) hv2
  obtain ⟨-, H⟩ := juliaSeries_coeff_padic p hp (fun _ => 1)
  obtain ⟨hA, -, -, -, hval⟩ := H v hjul
  have hnd : ¬ (p : ℤ) ∣ (fun _ => (1 : ℤ)) 2 * (fun _ => (1 : ℤ)) p := by
    simpa using (Nat.prime_iff_prime_int.mp hp).not_dvd_one
  have hv := hval hnd
  refine ⟨by rw [StirlingLog.expSubOne_eq_substSeries]; exact hjul, c2, c3, c4,
    ⟨⟨by omega, by rw [hv]; norm_num⟩, ?_⟩, hv⟩
  rintro m ⟨hm2, hm⟩
  by_contra hlt
  push Not at hlt
  exact absurd hm (not_lt.mpr (PIntegral.padicValRat_nonneg hp (hA m hm2 hlt)))

end EveryIntegerSubstitutionMatrixHasPThPower
