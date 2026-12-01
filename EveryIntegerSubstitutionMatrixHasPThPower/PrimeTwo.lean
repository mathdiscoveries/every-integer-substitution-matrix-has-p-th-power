/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import EveryIntegerSubstitutionMatrixHasPThPower.Bell
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

set_option autoImplicit false

@[expose] public section

namespace EveryIntegerSubstitutionMatrixHasPThPower.PrimeTwo

/-- The first four Bell rows for singleton weight one and block weights x and y. -/
def fourRows (x y : ℤ) : Matrix (Fin 4) (Fin 4) ℤ :=
  !![1, 0, 0, 0; 0, 1, 0, 0; 0, x, 1, 0; 0, y, 3 * x, 1]

theorem square_fourRows (x y : ℤ) :
    fourRows x y ^ 2 =
      !![1, 0, 0, 0; 0, 1, 0, 0; 0, 2 * x, 1, 0;
         0, 2 * y + 3 * x ^ 2, 6 * x, 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [fourRows, pow_two, Matrix.mul_apply, Fin.sum_univ_four] <;> ring

theorem square_fourRows_mod_two (x y : ℤ) :
    (fourRows x y ^ 2).map (Int.cast : ℤ → ZMod 2) =
      !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, (x : ZMod 2) ^ 2, 0, 1] := by
  have c2 : (2 : ZMod 2) = 0 := by decide
  have c3 : (3 : ZMod 2) = 1 := by decide
  have c6 : (6 : ZMod 2) = 0 := by decide
  rw [square_fourRows]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [Matrix.map_apply] <;> simp [c2, c3, c6]

theorem square_fourRows_eq_one_iff (x y : ℤ) :
    (fourRows x y ^ 2).map (Int.cast : ℤ → ZMod 2) = 1 ↔ (2 : ℤ) ∣ x * x := by
  have divisibility : (2 : ℤ) ∣ x * x ↔ (x : ZMod 2) ^ 2 = 0 := by
    simpa [pow_two] using (ZMod.intCast_zmod_eq_zero_iff_dvd (x * x) 2).symm
  rw [square_fourRows_mod_two, divisibility]
  constructor
  · intro equal
    exact congrArg (fun M : Matrix (Fin 4) (Fin 4) (ZMod 2) => M 3 1) equal
  · intro zero
    rw [zero]
    decide

/-- The leading three-by-three square is the identity in characteristic two. -/
theorem square_leading_three_mod_two (x y : ℤ) :
    (((fourRows x y).submatrix (Fin.castSucc : Fin 3 → Fin 4) Fin.castSucc) ^ 2).map
      (Int.cast : ℤ → ZMod 2) = 1 := by
  have c2 : (2 : ZMod 2) = 0 := by decide
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [fourRows, Matrix.mul_apply, Matrix.submatrix_apply, pow_two,
      Fin.sum_univ_three, Matrix.one_apply, Matrix.map_apply]
  ring_nf
  simp [c2]

theorem boundary_integer (x y : ℤ) :
    (fourRows x y ^ 2) 3 1 = 2 * y + 3 * x ^ 2 := by
  rw [square_fourRows]
  rfl

theorem boundary_mod_two (x y : ℤ) :
    (((fourRows x y ^ 2) 3 1 : ℤ) : ZMod 2) = (x : ZMod 2) := by
  have squares : ∀ t : ZMod 2, t ^ 2 = t := by decide
  have eq := congrArg (fun M : Matrix (Fin 4) (Fin 4) (ZMod 2) => M 3 1)
    (square_fourRows_mod_two x y)
  exact eq.trans (squares (x : ZMod 2))

theorem substMatrix_four (a : ℕ → ℤ) : substMatrix a 4 = fourRows (a 2) (a 3) := by
  have h0 : Finset.antidiagonal (0 : ℕ) = {(0, 0)} := by decide
  have h1 : Finset.antidiagonal (1 : ℕ) = {(0, 1), (1, 0)} := by decide
  have h2 : Finset.antidiagonal (2 : ℕ) = {(0, 2), (1, 1), (2, 0)} := by decide
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [fourRows, substMatrix, partialBell, substCoeff, h0, h1, h2, Nat.choose]
  ring

/-- C1 at two: every integral jet has trivial square on its leading three rows. -/
theorem leading_three (a : ℕ → ℤ) :
    (substMatrix a 3 ^ 2).map (Int.cast : ℤ → ZMod 2) = 1 := by
  have restrict : substMatrix a 3 =
      (substMatrix a 4).submatrix (Fin.castSucc : Fin 3 → Fin 4) Fin.castSucc := rfl
  rw [restrict, substMatrix_four]
  exact square_leading_three_mod_two _ _

/-- C2 at two: only entry (3,1) can differ from the identity. -/
theorem leading_four (a : ℕ → ℤ) :
    (substMatrix a 4 ^ 2).map (Int.cast : ℤ → ZMod 2) =
      !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, (a 2 : ZMod 2) ^ 2, 0, 1] := by
  rw [substMatrix_four, square_fourRows_mod_two]

theorem leading_four_eq_one_iff (a : ℕ → ℤ) :
    (substMatrix a 4 ^ 2).map (Int.cast : ℤ → ZMod 2) = 1 ↔ (2 : ℤ) ∣ a 2 * a 2 := by
  rw [substMatrix_four, square_fourRows_eq_one_iff]

/-- C3 at two in the integer matrix, before reduction. -/
theorem entry_integer (a : ℕ → ℤ) :
    (substMatrix a 4 ^ 2) 3 1 = 2 * a 3 + 3 * (a 2) ^ 2 := by
  rw [substMatrix_four, boundary_integer]

theorem entry_mod_two (a : ℕ → ℤ) :
    (((substMatrix a 4 ^ 2) 3 1 : ℤ) : ZMod 2) = (a 2 : ZMod 2) := by
  rw [substMatrix_four, boundary_mod_two]

end EveryIntegerSubstitutionMatrixHasPThPower.PrimeTwo
