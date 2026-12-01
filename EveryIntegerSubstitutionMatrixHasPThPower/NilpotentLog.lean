/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib

set_option autoImplicit false

/-!
# Exponential and logarithm of a nilpotent element

For an element `N` of a `ℚ`-algebra with `N ^ n = 0`, a rational power series `F` is
evaluated at `N` by truncating it below degree `n`. This evaluation is a ring
homomorphism, and it carries the substitution of power series to the substitution of
their values. Mathlib's identities `exp (log (1 + X)) = 1 + X` and
`log (1 + (exp X - 1)) = X` then give the two inverse laws for nilpotent elements.
-/

@[expose] public noncomputable section

namespace EveryIntegerSubstitutionMatrixHasPThPower

namespace NilpotentLog

variable {A : Type*} [Ring A] [Algebra ℚ A]

/-- Evaluation of a rational power series at `N` through degree `n - 1`. When
`N ^ n = 0` every omitted term vanishes. -/
def nilEval (N : A) (n : ℕ) : PowerSeries ℚ →ₗ[ℚ] A :=
  (Polynomial.aeval N).toLinearMap ∘ₗ PowerSeries.trunc n

theorem nilEval_apply (N : A) (n : ℕ) (F : PowerSeries ℚ) :
    nilEval N n F = Polynomial.aeval N (PowerSeries.trunc n F) := rfl

/-- The truncated sum. -/
theorem nilEval_eq_sum (N : A) (n : ℕ) (F : PowerSeries ℚ) :
    nilEval N n F = ∑ m ∈ Finset.range n, PowerSeries.coeff m F • N ^ m := by
  rw [nilEval_apply, Polynomial.aeval_def, PowerSeries.eval₂_trunc_eq_sum_range]
  apply Finset.sum_congr rfl
  intro m _
  rw [Algebra.smul_def]

/-- A polynomial is not changed by truncation once `N ^ n = 0`. -/
theorem aeval_trunc_coe {N : A} {n : ℕ} (hN : N ^ n = 0) (P : Polynomial ℚ) :
    Polynomial.aeval N (PowerSeries.trunc n (P : PowerSeries ℚ)) = Polynomial.aeval N P := by
  have hdvd : (Polynomial.X : Polynomial ℚ) ^ n ∣ P - PowerSeries.trunc n (P : PowerSeries ℚ) := by
    rw [Polynomial.X_pow_dvd_iff]
    intro d hd
    rw [Polynomial.coeff_sub, PowerSeries.coeff_trunc, if_pos hd, Polynomial.coeff_coe, sub_self]
  obtain ⟨Q, hQ⟩ := hdvd
  have h := congrArg (Polynomial.aeval N) hQ
  rw [map_sub, map_mul, map_pow, Polynomial.aeval_X, hN, zero_mul, sub_eq_zero] at h
  exact h.symm

theorem nilEval_mul {N : A} {n : ℕ} (hN : N ^ n = 0) (F G : PowerSeries ℚ) :
    nilEval N n (F * G) = nilEval N n F * nilEval N n G := by
  rw [nilEval_apply, nilEval_apply, nilEval_apply, ← PowerSeries.trunc_trunc_mul_trunc,
    ← Polynomial.coe_mul, aeval_trunc_coe hN, map_mul]

theorem nilEval_one {N : A} {n : ℕ} (hN : N ^ n = 0) : nilEval N n 1 = 1 := by
  rw [nilEval_apply, ← Polynomial.coe_one, aeval_trunc_coe hN, map_one]

theorem nilEval_X {N : A} {n : ℕ} (hN : N ^ n = 0) : nilEval N n PowerSeries.X = N := by
  rw [nilEval_apply, ← Polynomial.coe_X, aeval_trunc_coe hN, Polynomial.aeval_X]

theorem nilEval_pow {N : A} {n : ℕ} (hN : N ^ n = 0) (F : PowerSeries ℚ) (k : ℕ) :
    nilEval N n (F ^ k) = nilEval N n F ^ k := by
  induction k with
  | zero => rw [pow_zero, pow_zero, nilEval_one hN]
  | succ k ih => rw [pow_succ, pow_succ, nilEval_mul hN, ih]

/-- Every value of the evaluation commutes with `N`. -/
theorem commute_nilEval (N : A) (n : ℕ) (F : PowerSeries ℚ) : Commute N (nilEval N n F) := by
  have h := (Commute.all (Polynomial.X : Polynomial ℚ) (PowerSeries.trunc n F)).map
    (Polynomial.aeval N)
  rwa [Polynomial.aeval_X] at h

/-- A series without constant term takes a value whose `n`-th power vanishes. -/
theorem nilEval_pow_eq_zero {N : A} {n : ℕ} (hN : N ^ n = 0) (F : PowerSeries ℚ)
    (hF : PowerSeries.constantCoeff F = 0) : nilEval N n F ^ n = 0 := by
  obtain ⟨G, rfl⟩ := PowerSeries.X_dvd_iff.mpr hF
  rw [nilEval_mul hN, nilEval_X hN, (commute_nilEval N n G).mul_pow, hN, zero_mul]

/-- A power of a series without constant term has no coefficients below its exponent. -/
theorem coeff_pow_eq_zero_of_lt {a : PowerSeries ℚ} (ha : PowerSeries.constantCoeff a = 0)
    {m d : ℕ} (hmd : m < d) : PowerSeries.coeff m (a ^ d) = 0 := by
  have hX : (PowerSeries.X : PowerSeries ℚ) ^ d ∣ a ^ d :=
    pow_dvd_pow_of_dvd (PowerSeries.X_dvd_iff.mpr ha) d
  exact PowerSeries.X_pow_dvd_iff.mp hX m hmd

/-- Evaluation carries substitution of power series to substitution of values. -/
theorem nilEval_subst {N : A} {n : ℕ} (hN : N ^ n = 0) (f a : PowerSeries ℚ)
    (ha : PowerSeries.constantCoeff a = 0) :
    nilEval N n (f.subst a) =
      ∑ d ∈ Finset.range n, PowerSeries.coeff d f • nilEval N n a ^ d := by
  have trunc_eq : PowerSeries.trunc n (f.subst a) =
      PowerSeries.trunc n (∑ d ∈ Finset.range n, PowerSeries.coeff d f • a ^ d) := by
    ext m
    rw [PowerSeries.coeff_trunc, PowerSeries.coeff_trunc]
    split_ifs with hm
    · rw [PowerSeries.coeff_subst' (PowerSeries.HasSubst.of_constantCoeff_zero' ha), map_sum]
      rw [finsum_eq_sum_of_support_subset _ (s := Finset.range n) ?_]
      · apply Finset.sum_congr rfl
        intro d _
        rw [PowerSeries.coeff_smul]
      · intro d hd
        rw [Function.mem_support] at hd
        rw [Finset.coe_range, Set.mem_Iio]
        by_contra hdn
        apply hd
        rw [coeff_pow_eq_zero_of_lt ha (by omega), smul_zero]
    · rfl
  rw [nilEval_apply, trunc_eq, ← nilEval_apply, map_sum]
  apply Finset.sum_congr rfl
  intro d _
  rw [map_smul, nilEval_pow hN]

/-- `nilEval N n (exp)` is the nilpotent exponential of `N`. -/
theorem nilEval_exp {N : A} {n : ℕ} (hN : N ^ n = 0) :
    nilEval N n (PowerSeries.exp ℚ) = IsNilpotent.exp N := by
  rw [nilEval_eq_sum, IsNilpotent.exp_eq_sum hN]
  apply Finset.sum_congr rfl
  intro m _
  rw [PowerSeries.coeff_exp, Algebra.algebraMap_self, RingHom.id_apply, one_div]

/-- **exp ∘ log.** For `N ^ n = 0`, the exponential of
`log (1 + N) = ∑_{k < n} (-1)^(k+1) N^k / k` is `1 + N`. -/
theorem exp_nilEval_log {N : A} {n : ℕ} (hN : N ^ n = 0) :
    IsNilpotent.exp (nilEval N n (PowerSeries.log ℚ)) = 1 + N := by
  have hY := nilEval_pow_eq_zero hN (PowerSeries.log ℚ) PowerSeries.constantCoeff_log
  have h := congrArg (nilEval N n) (PowerSeries.subst_exp_log ℚ)
  rw [nilEval_subst hN _ _ PowerSeries.constantCoeff_log, map_add, nilEval_one hN,
    nilEval_X hN] at h
  rw [IsNilpotent.exp_eq_sum hY, ← h]
  apply Finset.sum_congr rfl
  intro m _
  rw [PowerSeries.coeff_exp, Algebra.algebraMap_self, RingHom.id_apply, one_div]

/-- **log ∘ exp.** For `L ^ n = 0` with `(exp L - 1) ^ n = 0`, the logarithm
`∑_{k < n} (-1)^(k+1) (exp L - 1)^k / k` of `exp L` is `L`. -/
theorem nilEval_log_exp {L : A} {n : ℕ} (hL : L ^ n = 0) :
    nilEval (IsNilpotent.exp L - 1) n (PowerSeries.log ℚ) = L := by
  have hE : PowerSeries.constantCoeff (PowerSeries.exp ℚ - 1) = 0 := by
    simp [PowerSeries.constantCoeff_exp]
  have h := congrArg (nilEval L n) (PowerSeries.subst_log_exp_sub_one ℚ)
  rw [nilEval_subst hL _ _ hE, nilEval_X hL, map_sub, nilEval_exp hL, nilEval_one hL] at h
  exact (nilEval_eq_sum (IsNilpotent.exp L - 1) n (PowerSeries.log ℚ)).trans h

end NilpotentLog

end EveryIntegerSubstitutionMatrixHasPThPower
