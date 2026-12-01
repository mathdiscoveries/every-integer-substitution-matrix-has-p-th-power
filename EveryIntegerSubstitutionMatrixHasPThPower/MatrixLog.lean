/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import EveryIntegerSubstitutionMatrixHasPThPower.NilpotentLog
public import EveryIntegerSubstitutionMatrixHasPThPower.PIntegral
public import EveryIntegerSubstitutionMatrixHasPThPower.JetExponential
public import Mathlib

set_option autoImplicit false

/-!
# The exp/log criterion for unitriangular integer matrices (claim C0)

For a lower unitriangular `U ∈ M_n(ℤ)` the finite logarithm
`log U = ∑_{k=1}^{n-1} (-1)^(k-1) (U - I)^k / k` satisfies `exp (log U) = U`, so
`U ^ N = exp (N log U)`. Bounds `ν_p(p^k / k!) ≥ 1` and `ν_p(p^k / k) ≥ 1` then give
`U ^ (p^(m+1)) ≡ I (mod p)` exactly when `p^m log U` has `p`-integral entries.
-/

@[expose] public noncomputable section

namespace EveryIntegerSubstitutionMatrixHasPThPower

open NilpotentLog

/-- The finite rational matrix logarithm `log U = ∑_{k=1}^{n-1} (-1)^(k-1) (U - I)^k / k` of
an integer `n × n` matrix, computed over `ℚ`. The sign `(-1)^(k+1)` equals `(-1)^(k-1)` for
`k ≥ 1`. -/
def matrixLog {n : ℕ} (U : Matrix (Fin n) (Fin n) ℤ) : Matrix (Fin n) (Fin n) ℚ :=
  ∑ k ∈ Finset.Ico 1 n, ((-1 : ℚ) ^ (k + 1) / k) • (U.map (Int.cast : ℤ → ℚ) - 1) ^ k

namespace MatrixLog

theorem matrixLog_eq_nilEval {n : ℕ} (U : Matrix (Fin n) (Fin n) ℤ) :
    matrixLog U = nilEval (U.map (Int.cast : ℤ → ℚ) - 1) n (PowerSeries.log ℚ) := by
  rw [nilEval_eq_sum]
  unfold matrixLog
  rcases n with _ | n
  · simp
  · rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos n),
      PowerSeries.coeff_log, if_pos rfl, zero_smul, zero_add]
    apply Finset.sum_congr rfl
    intro k hk
    have hk0 : k ≠ 0 := by
      have := (Finset.mem_Ico.mp hk).1
      omega
    rw [PowerSeries.coeff_log, if_neg hk0, Algebra.algebraMap_self, RingHom.id_apply]

/-- For a lower unitriangular integer matrix, `(U - I)^n = 0` over `ℚ`. -/
theorem sub_one_pow_eq_zero {n : ℕ} (U : Matrix (Fin n) (Fin n) ℤ)
    (hU : ∀ i j : Fin n, i < j → U i j = 0) (hU' : ∀ i : Fin n, U i i = 1) :
    (U.map (Int.cast : ℤ → ℚ) - 1) ^ n = 0 := by
  refine Matrix.ext fun i j => matrix_pow_entry_zero_of_rank _ Fin.val ?_ n i j
    (by have := i.isLt; omega)
  intro a b hab
  rcases hab.lt_or_eq with h | h
  · have hne : a ≠ b := fun e => h.ne (congrArg Fin.val e)
    simp [Matrix.sub_apply, Matrix.map_apply, hU a b h, Matrix.one_apply_ne hne]
  · obtain rfl : a = b := Fin.ext h
    simp [Matrix.sub_apply, Matrix.map_apply, hU' a]

theorem cast_one_apply {n : ℕ} {R : Type*} [Ring R] (i j : Fin n) :
    (((1 : Matrix (Fin n) (Fin n) ℤ) i j : ℤ) : R) = (1 : Matrix (Fin n) (Fin n) R) i j := by
  rw [Matrix.one_apply, Matrix.one_apply]
  split_ifs <;> simp

/-- Entrywise reduction modulo `p` is the identity exactly when `p` divides every entry of
`V - I`. -/
theorem map_eq_one_iff {n p : ℕ} (V : Matrix (Fin n) (Fin n) ℤ) :
    V.map (Int.cast : ℤ → ZMod p) = 1 ↔
      ∀ i j, (p : ℤ) ∣ V i j - (1 : Matrix (Fin n) (Fin n) ℤ) i j := by
  simp only [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, sub_eq_zero, cast_one_apply]
  constructor
  · intro h i j
    have := congrFun (congrFun h i) j
    rwa [Matrix.map_apply] at this
  · intro h
    ext i j
    rw [Matrix.map_apply, h i j]

/-- `(exp (p X) - I) / p` has `p`-integral entries when `X` does. -/
theorem exp_smul_sub_one_div_mem {n p : ℕ} (hp : p.Prime) (X : Matrix (Fin n) (Fin n) ℚ)
    (hX : ∀ i j, IsPIntegral p (X i j)) (hpX : ((p : ℚ) • X) ^ n = 0) (i j : Fin n) :
    IsPIntegral p ((IsNilpotent.exp ((p : ℚ) • X) - 1) i j / p) := by
  rcases n with _ | n
  · exact i.elim0
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  rw [IsNilpotent.exp_eq_sum hpX, Finset.sum_range_succ']
  simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, inv_one, one_smul, add_sub_cancel_right]
  rw [Matrix.sum_apply, Finset.sum_div]
  apply Subring.sum_mem (PIntegral.subring hp)
  intro k _
  rw [PIntegral.mem_subring, Matrix.smul_apply, smul_pow, Matrix.smul_apply, smul_eq_mul,
    smul_eq_mul]
  have hf : ((k + 1).factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (k + 1)
  have e : ((k + 1).factorial : ℚ)⁻¹ * ((p : ℚ) ^ (k + 1) * (X ^ (k + 1)) i j) / p =
      ((p : ℚ) ^ (k + 1) / ((k + 1).factorial : ℕ) / p) * (X ^ (k + 1)) i j := by
    field_simp
  rw [e]
  exact PIntegral.mul hp (PIntegral.pow_div_factorial hp (by omega))
    (PIntegral.matrix_pow_mem (PIntegral.subring hp) X hX _ i j)

/-- `log (I + p B) / p` has `p`-integral entries for an integer matrix `B`. -/
theorem log_smul_div_mem {n p : ℕ} (hp : p.Prime) (B : Matrix (Fin n) (Fin n) ℤ) (i j : Fin n) :
    IsPIntegral p ((∑ k ∈ Finset.range n, PowerSeries.coeff k (PowerSeries.log ℚ) •
      ((p : ℚ) • B.map (Int.cast : ℤ → ℚ)) ^ k) i j / p) := by
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  rw [Matrix.sum_apply, Finset.sum_div]
  apply Subring.sum_mem (PIntegral.subring hp)
  intro k _
  rw [PIntegral.mem_subring, Matrix.smul_apply, smul_pow, Matrix.smul_apply, smul_eq_mul,
    smul_eq_mul]
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simpa using PIntegral.intCast hp 0
  have hk0 : (k : ℚ) ≠ 0 := by exact_mod_cast hk.ne'
  rw [PowerSeries.coeff_log, if_neg hk.ne', Algebra.algebraMap_self, RingHom.id_apply]
  have e : (-1 : ℚ) ^ (k + 1) / k * ((p : ℚ) ^ k * (B.map (Int.cast : ℤ → ℚ) ^ k) i j) / p =
      ((-1 : ℤ) ^ (k + 1) : ℤ) * ((p : ℚ) ^ k / (k : ℕ) / p) *
        (B.map (Int.cast : ℤ → ℚ) ^ k) i j := by
    push_cast
    field_simp
  rw [e]
  refine PIntegral.mul hp (PIntegral.mul hp (PIntegral.intCast hp _)
    (PIntegral.pow_div_self hp hk)) ?_
  exact PIntegral.matrix_pow_mem (PIntegral.subring hp) _
    (fun a b => PIntegral.intCast hp (B a b)) _ i j

/-- **C0 (exp/log criterion).** For a lower unitriangular `U ∈ M_n(ℤ)`,
`U ^ (p^(m+1)) ≡ I (mod p)` if and only if `p^m log U` has `p`-integral entries. -/
theorem criterion (p : ℕ) (hp : p.Prime) (n : ℕ) (U : Matrix (Fin n) (Fin n) ℤ)
    (hU : ∀ i j : Fin n, i < j → U i j = 0) (hU' : ∀ i : Fin n, U i i = 1) (m : ℕ) :
    (U ^ p ^ (m + 1)).map (Int.cast : ℤ → ZMod p) = 1 ↔
      ∀ i j : Fin n, IsPIntegral p ((p : ℚ) ^ m * matrixLog U i j) := by
  have hN := sub_one_pow_eq_zero U hU hU'
  have hLe := matrixLog_eq_nilEval U
  have hL : matrixLog U ^ n = 0 := by
    rw [hLe]
    exact nilEval_pow_eq_zero hN _ PowerSeries.constantCoeff_log
  have hexp : IsNilpotent.exp (matrixLog U) = U.map (Int.cast : ℤ → ℚ) := by
    rw [hLe, exp_nilEval_log hN, add_sub_cancel]
  have hpow (k : ℕ) :
      (U ^ k).map (Int.cast : ℤ → ℚ) = IsNilpotent.exp (k • matrixLog U) := by
    rw [jet_exp_nsmul (matrixLog U) ⟨n, hL⟩ k, hexp]
    exact Matrix.map_pow U (Int.castRingHom ℚ) k
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  rw [map_eq_one_iff]
  constructor
  · intro hdiv
    choose A hA using hdiv
    let B : Matrix (Fin n) (Fin n) ℤ := Matrix.of A
    have hY : ((p ^ (m + 1) : ℕ) • matrixLog U) ^ n = 0 := by
      rw [smul_pow, hL, smul_zero]
    have hW : IsNilpotent.exp ((p ^ (m + 1) : ℕ) • matrixLog U) - 1 =
        (p : ℚ) • B.map (Int.cast : ℤ → ℚ) := by
      rw [← hpow]
      ext i j
      have hq : (((U ^ p ^ (m + 1)) i j : ℤ) : ℚ) -
          (((1 : Matrix (Fin n) (Fin n) ℤ) i j : ℤ) : ℚ) = (p : ℚ) * (A i j : ℚ) := by
        exact_mod_cast hA i j
      rw [cast_one_apply] at hq
      simpa [Matrix.sub_apply, Matrix.map_apply, Matrix.smul_apply, B] using hq
    have hlog := nilEval_log_exp hY
    rw [hW, nilEval_eq_sum] at hlog
    intro i j
    have key := log_smul_div_mem hp B i j
    rw [hlog, Matrix.smul_apply, nsmul_eq_mul, Nat.cast_pow] at key
    have e : (p : ℚ) ^ (m + 1) * matrixLog U i j / p = (p : ℚ) ^ m * matrixLog U i j := by
      field_simp
      ring
    rwa [e] at key
  · intro hint i j
    let X : Matrix (Fin n) (Fin n) ℚ := ((p : ℚ) ^ m) • matrixLog U
    have hX : ∀ a b, IsPIntegral p (X a b) := fun a b => hint a b
    have hYeq : ((p ^ (m + 1) : ℕ) • matrixLog U) = (p : ℚ) • X := by
      ext a b
      simp only [X, Matrix.smul_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_pow]
      ring
    have hpX : ((p : ℚ) • X) ^ n = 0 := by
      rw [← hYeq, smul_pow, hL, smul_zero]
    have hq := congrFun (congrFun (hpow (p ^ (m + 1))) i) j
    rw [hYeq, Matrix.map_apply] at hq
    apply PIntegral.int_dvd hp
    have hcast : (((U ^ p ^ (m + 1)) i j - (1 : Matrix (Fin n) (Fin n) ℤ) i j : ℤ) : ℚ) =
        (IsNilpotent.exp ((p : ℚ) • X) - 1) i j := by
      rw [Matrix.sub_apply, ← hq, Int.cast_sub, cast_one_apply]
    rw [hcast]
    exact exp_smul_sub_one_div_mem hp X hX hpX i j

end MatrixLog

end EveryIntegerSubstitutionMatrixHasPThPower
