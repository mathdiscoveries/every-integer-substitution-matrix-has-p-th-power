/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import EveryIntegerSubstitutionMatrixHasPThPower.ColumnCriterion
public import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

set_option autoImplicit false

@[expose] public noncomputable section

namespace EveryIntegerSubstitutionMatrixHasPThPower

open PowerSeries

/-- The exponential generating series of one column of the frozen Bell recurrence. -/
def bellColumn (a : ℕ → ℤ) (j : ℕ) : PowerSeries ℚ :=
  PowerSeries.mk fun i => (partialBell a i j : ℚ) / i.factorial

private theorem coeff_derivative_column (a : ℕ → ℤ) (i j : ℕ) :
    coeff i (derivative (bellColumn a j)) = (partialBell a (i+1) j : ℚ) / i.factorial := by
  rw [coeff_derivative, bellColumn, coeff_mk, Nat.factorial_succ]
  push_cast
  field_simp

/-- Choosing the block containing the first label differentiates a column. -/
theorem derivative_bellColumn_succ (a : ℕ → ℤ) (j : ℕ) :
    derivative (bellColumn a (j+1)) = derivative (bellColumn a 1) * bellColumn a j := by
  ext n
  rw [coeff_derivative_column, partialBell, Int.cast_sum, div_eq_mul_inv, Finset.sum_mul, coeff_mul]
  apply Finset.sum_congr rfl
  intro kl hkl
  rw [coeff_derivative_column, partialBell_column_one, bellColumn, coeff_mk]
  push_cast
  have hsum := Finset.mem_antidiagonal.mp hkl
  have hnat := Nat.choose_mul_factorial_mul_factorial (show kl.1 ≤ n by omega)
  rw [show n - kl.1 = kl.2 by omega] at hnat
  have hf : (n.choose kl.1 : ℚ) * kl.1.factorial * kl.2.factorial = n.factorial := by
    exact_mod_cast hnat
  field_simp
  linear_combination (substCoeff a (kl.1+1) : ℚ) * (partialBell a kl.2 j : ℚ) * hf

private theorem constant_bellColumn_succ (a : ℕ → ℤ) (j : ℕ) :
    constantCoeff (bellColumn a (j+1)) = 0 := by
  simp [← coeff_zero_eq_constantCoeff_apply, bellColumn, partialBell]

/-- The j-th Bell column represents the j-th divided power of the substitution
series. The coefficient normalization is over the rationals. -/
theorem bellColumn_mul_factorial (a : ℕ → ℤ) (j : ℕ) :
    bellColumn a j * C (j.factorial : ℚ) = bellColumn a 1 ^ j := by
  induction j with
  | zero =>
    ext n
    cases n <;> simp [bellColumn, partialBell]
  | succ j ih =>
    apply derivative.ext
    · rw [Derivation.leibniz, derivative_C, derivative_bellColumn_succ, derivative_pow]
      simp only [smul_eq_mul, mul_zero, zero_add, Nat.add_sub_cancel, Nat.factorial_succ,
        Nat.cast_mul, map_mul, ← ih]
      push_cast
      simp only [map_add, map_natCast, map_one]
      ring
    · rw [map_mul, map_pow, constant_bellColumn_succ, zero_mul, constant_bellColumn_succ]
      simp

end EveryIntegerSubstitutionMatrixHasPThPower
