/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib

set_option autoImplicit false

@[expose] public section

namespace EveryIntegerSubstitutionMatrixHasPThPower

/-- The substitution has linear coefficient one. The Bell recurrence uses positive indices. -/
def substCoeff (a : ℕ → ℤ) (m : ℕ) : ℤ := if m = 1 then 1 else a m

/-- Integer partial Bell polynomial `B_{i,j}(1, a 2, a 3, …)`. -/
def partialBell (a : ℕ → ℤ) : ℕ → ℕ → ℤ
  | 0, 0 => 1
  | _ + 1, 0 => 0
  | 0, _ + 1 => 0
  | i + 1, j + 1 =>
    ∑ kl ∈ Finset.HasAntidiagonal.antidiagonal i,
      (i.choose kl.1 : ℤ) * substCoeff a (kl.1 + 1) * partialBell a kl.2 j

/-- Leading `n × n` block `J_n` of the integer substitution matrix, indexed from zero. -/
def substMatrix (a : ℕ → ℤ) (n : ℕ) : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun i j => partialBell a i j

/-- Leading `n × n` block `S_n` of the Stirling numbers of the second kind, indexed from zero. -/
def stirlingMatrix (n : ℕ) : Matrix (Fin n) (Fin n) ℕ :=
  Matrix.of fun i j => Nat.stirlingSecond i j

/-- Membership in `ℤ_(p)`: `p` does not divide the reduced denominator of `q`. -/
def IsPIntegral (p : ℕ) (q : ℚ) : Prop :=
  ¬ (p : ℕ) ∣ q.den

/-- Finite rational matrix logarithm `log U = ∑_{k=1}^{n-1} (-1)^(k-1) (U - I)^k / k`. -/
noncomputable def matrixLog {n : ℕ} (U : Matrix (Fin n) (Fin n) ℤ) : Matrix (Fin n) (Fin n) ℚ :=
  ∑ k ∈ Finset.Ico 1 n, ((-1 : ℚ) ^ (k + 1) / k) • (U.map (Int.cast : ℤ → ℚ) - 1) ^ k

/-- The divided-power series `f(x) = x + ∑_{m ≥ 2} a m · x^m / m!` over `ℚ`. -/
noncomputable def substSeries (a : ℕ → ℤ) : PowerSeries ℚ :=
  PowerSeries.mk fun m => if m = 0 then 0 else (substCoeff a m : ℚ) / (m.factorial : ℚ)

/-- The divided-power coefficient `v_m = m! [x^m] v`. -/
noncomputable def dividedCoeff (v : PowerSeries ℚ) (m : ℕ) : ℚ :=
  (m.factorial : ℚ) * PowerSeries.coeff m v

/-- The derivation `v d/dx` on `ℚ⟦x⟧`: `g ↦ v · g'`. -/
noncomputable def vectorFieldAction (v g : PowerSeries ℚ) : PowerSeries ℚ :=
  v * PowerSeries.derivative (R := ℚ) g

/-- Coefficientwise exponential flow `exp(v d/dx)(x)` for `v ∈ x²ℚ⟦x⟧`. -/
noncomputable def vectorFieldFlow (v : PowerSeries ℚ) : PowerSeries ℚ :=
  PowerSeries.mk fun m => ∑ k ∈ Finset.range (m + 1),
    PowerSeries.coeff m ((vectorFieldAction v)^[k] PowerSeries.X) / (k.factorial : ℚ)

/-- `v` is a Julia series of `f`: `v ∈ x²ℚ⟦x⟧` and `exp(v d/dx)(x) = f`. -/
def IsJuliaSeries (f v : PowerSeries ℚ) : Prop :=
  PowerSeries.coeff 0 v = 0 ∧ PowerSeries.coeff 1 v = 0 ∧ vectorFieldFlow v = f

/-- C1: `J_d ^ p ≡ I_d (mod p)` with `d = C(p, 2) + 2`. -/
theorem substMatrix_pow_prime_eq_one (p : ℕ) (hp : p.Prime) (a : ℕ → ℤ) :
    (substMatrix a (p.choose 2 + 2) ^ p).map (Int.cast : ℤ → ZMod p) = 1 := by sorry

/-- C2 (shape): `J_{d+1} ^ p ≡ I_{d+1} (mod p)` away from entry `(d, 1)`. -/
theorem substMatrix_succ_pow_prime_off_corner (p : ℕ) (hp : p.Prime) (a : ℕ → ℤ)
    (i j : Fin (p.choose 2 + 2 + 1))
    (hij : ¬ (i = Fin.last (p.choose 2 + 2) ∧ (j : ℕ) = 1)) :
    (substMatrix a (p.choose 2 + 2 + 1) ^ p).map (Int.cast : ℤ → ZMod p) i j =
      (1 : Matrix (Fin (p.choose 2 + 2 + 1)) (Fin (p.choose 2 + 2 + 1)) (ZMod p)) i j := by sorry

/-- C2 (criterion): `J_{d+1} ^ p ≡ I_{d+1} (mod p)` iff `p ∣ a_2 · a_p`. -/
theorem substMatrix_succ_pow_prime_eq_one_iff (p : ℕ) (hp : p.Prime) (a : ℕ → ℤ) :
    (substMatrix a (p.choose 2 + 2 + 1) ^ p).map (Int.cast : ℤ → ZMod p) = 1 ↔
      (p : ℤ) ∣ a 2 * a p := by sorry

/-- C3 (odd prime `p = 2h + 1`): `(J^p)(d, 1) ≡ h! (-1/2)^h a_2^(h+1) a_p^h (mod p)`. -/
theorem substMatrix_succ_pow_prime_corner_odd (p h : ℕ) (hp : p.Prime) (hph : p = 2 * h + 1)
    (a : ℕ → ℤ) (j : Fin (p.choose 2 + 2 + 1)) (hj : (j : ℕ) = 1) :
    (substMatrix a (p.choose 2 + 2 + 1) ^ p).map (Int.cast : ℤ → ZMod p)
        (Fin.last (p.choose 2 + 2)) j =
      (h.factorial : ZMod p) * (-(2 : ZMod p)⁻¹) ^ h * (a 2 : ZMod p) ^ (h + 1) *
        (a p : ZMod p) ^ h := by sorry

/-- C3 (`p = 2`, over `ℤ`): `(J^2)(3, 1) = 2 a_3 + 3 a_2^2`. -/
theorem substMatrix_four_sq_corner (a : ℕ → ℤ) (j : Fin 4) (hj : (j : ℕ) = 1) :
    (substMatrix a 4 ^ 2) (Fin.last 3) j = 2 * a 3 + 3 * a 2 ^ 2 := by sorry

/-- C3 (`p = 2`, mod 2): `(J^2)(3, 1) ≡ a_2 (mod 2)`. -/
theorem substMatrix_four_sq_corner_mod_two (a : ℕ → ℤ) (j : Fin 4) (hj : (j : ℕ) = 1) :
    (substMatrix a 4 ^ 2).map (Int.cast : ℤ → ZMod 2) (Fin.last 3) j = (a 2 : ZMod 2) := by sorry

/-- C5 (Stirling cutoff): `S_n ^ p ≡ I_n (mod p)` iff `n ≤ C(p, 2) + 2`. -/
theorem stirlingMatrix_pow_prime_eq_one_iff (p : ℕ) (hp : p.Prime) (n : ℕ) (hn : 1 ≤ n) :
    (stirlingMatrix n ^ p).map (Nat.cast : ℕ → ZMod p) = 1 ↔ n ≤ p.choose 2 + 2 := by sorry

/-- C5 (order, `3 ≤ n ≤ d`): `S_n` mod `p` has multiplicative order `p`. -/
theorem orderOf_stirlingMatrix (p : ℕ) (hp : p.Prime) (n : ℕ) (h3 : 3 ≤ n)
    (hn : n ≤ p.choose 2 + 2) :
    orderOf ((stirlingMatrix n).map (Nat.cast : ℕ → ZMod p)) = p := by sorry

/-- C5 (order, `n ∈ {1, 2}`): `S_n` mod `p` has multiplicative order `1`. -/
theorem orderOf_stirlingMatrix_of_le_two (p : ℕ) (hp : p.Prime) (n : ℕ) (hn1 : 1 ≤ n)
    (hn2 : n ≤ 2) :
    orderOf ((stirlingMatrix n).map (Nat.cast : ℕ → ZMod p)) = 1 := by sorry

/-- C5 (odd prime corner): `(S^p)(d, 1) ≡ h! (-1/2)^h ≢ 0 (mod p)`. -/
theorem stirlingMatrix_succ_pow_prime_corner_odd (p h : ℕ) (hp : p.Prime)
    (hph : p = 2 * h + 1) (j : Fin (p.choose 2 + 2 + 1)) (hj : (j : ℕ) = 1) :
    (stirlingMatrix (p.choose 2 + 2 + 1) ^ p).map (Nat.cast : ℕ → ZMod p)
          (Fin.last (p.choose 2 + 2)) j =
        (h.factorial : ZMod p) * (-(2 : ZMod p)⁻¹) ^ h ∧
      (stirlingMatrix (p.choose 2 + 2 + 1) ^ p).map (Nat.cast : ℕ → ZMod p)
          (Fin.last (p.choose 2 + 2)) j ≠ 0 := by sorry

/-- C5 (`p = 2` corner): `(S^2)(3, 1) ≡ 1 (mod 2)`. -/
theorem stirlingMatrix_four_sq_corner_mod_two (j : Fin 4) (hj : (j : ℕ) = 1) :
    (stirlingMatrix 4 ^ 2).map (Nat.cast : ℕ → ZMod 2) (Fin.last 3) j = 1 := by sorry

/-- C0 (exp/log criterion): for lower unitriangular `U ∈ M_n(ℤ)`,
`U ^ (p^(m+1)) ≡ I_n (mod p)` iff every entry of `p^m log U` lies in `ℤ_(p)`. -/
theorem unitriangular_pow_eq_one_iff_matrixLog (p : ℕ) (hp : p.Prime) (n : ℕ) (hn : 1 ≤ n)
    (U : Matrix (Fin n) (Fin n) ℤ) (hupper : ∀ i j : Fin n, i < j → U i j = 0)
    (hdiag : ∀ i : Fin n, U i i = 1) (m : ℕ) :
    (U ^ p ^ (m + 1)).map (Int.cast : ℤ → ZMod p) = 1 ↔
      ∀ i j : Fin n, IsPIntegral p ((p : ℚ) ^ m * matrixLog U i j) := by sorry

/-- C4 (Julia series `p`-adic criterion): unique Julia series `v` of `substSeries a` with
`v_m ∈ ℤ_(p)` for `2 ≤ m < d`, `p v_d ≡ (J^p)(d, 1) (mod p ℤ_(p))`, and
`v_d ∈ ℤ_(p) ↔ p ∣ a_2 a_p` (else `ν_p(v_d) = -1`). -/
theorem juliaSeries_coeff_padic (p : ℕ) (hp : p.Prime) (a : ℕ → ℤ) :
    (∃! v : PowerSeries ℚ, IsJuliaSeries (substSeries a) v) ∧
      ∀ v : PowerSeries ℚ, IsJuliaSeries (substSeries a) v →
        (∀ m : ℕ, 2 ≤ m → m < p.choose 2 + 2 → IsPIntegral p (dividedCoeff v m)) ∧
        IsPIntegral p (p * dividedCoeff v (p.choose 2 + 2)) ∧
        IsPIntegral p ((p * dividedCoeff v (p.choose 2 + 2) -
          ((substMatrix a (p.choose 2 + 2 + 1) ^ p) (Fin.last (p.choose 2 + 2)) 1 : ℤ)) / p) ∧
        (IsPIntegral p (dividedCoeff v (p.choose 2 + 2)) ↔ (p : ℤ) ∣ a 2 * a p) ∧
        (¬ (p : ℤ) ∣ a 2 * a p → padicValRat p (dividedCoeff v (p.choose 2 + 2)) = -1) := by sorry

/-- C6 (Stirling iterative logarithm): unique `v ∈ x²ℚ⟦x⟧` with `v(e^x - 1) = e^x v(x)` and
`v_2 = 1`; it is the Julia series of `e^x - 1`, begins `x²/2 - x³/12 + x⁴/48`, and has first
`p`-adic pole at `d = C(p, 2) + 2` with `ν_p(v_d) = -1`. -/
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
          padicValRat p (dividedCoeff v (p.choose 2 + 2)) = -1 := by sorry

end EveryIntegerSubstitutionMatrixHasPThPower
