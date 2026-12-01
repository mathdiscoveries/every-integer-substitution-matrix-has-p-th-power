/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import EveryIntegerSubstitutionMatrixHasPThPower.Bell
public import Mathlib.Algebra.CharP.Lemmas
public import Mathlib.LinearAlgebra.Matrix.CharP
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

set_option autoImplicit false

@[expose] public section

namespace EveryIntegerSubstitutionMatrixHasPThPower.PrimeThree

/-- The strictly lower part through row five in characteristic three. The entries
that do not lie on a three-step path can be arbitrary. -/
def lower (x y z w u v : ZMod 3) : Matrix (Fin 6) (Fin 6) (ZMod 3) :=
  !![0,0,0,0,0,0; 0,0,0,0,0,0; 0,x,0,0,0,0;
     0,y,0,0,0,0; 0,z,y,0,0,0; 0,w,u,v,x,0]

/-- Only the path from column 1 through 2 and 4 to row 5 contributes. -/
theorem lower_cube (x y z w u v : ZMod 3) :
    lower x y z w u v ^ 3 = Matrix.single 5 1 (x ^ 2 * y) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [lower, Matrix.single, pow_succ, Matrix.mul_apply, Fin.sum_univ_succ]
  ring

private theorem integral_rows (a : ℕ → ℤ) :
    substMatrix a 6 =
      !![1,0,0,0,0,0; 0,1,0,0,0,0; 0,a 2,1,0,0,0;
         0,a 3,3*a 2,1,0,0; 0,a 4,4*a 3+3*(a 2)^2,6*a 2,1,0;
         0,a 5,5*a 4+10*a 2*a 3,10*a 3+15*(a 2)^2,10*a 2,1] := by
  have h0 : Finset.antidiagonal (0 : ℕ) = {(0,0)} := by decide
  have h1 : Finset.antidiagonal 1 = {(0,1),(1,0)} := by decide
  have h2 : Finset.antidiagonal 2 = {(0,2),(1,1),(2,0)} := by decide
  have h3 : Finset.antidiagonal 3 = {(0,3),(1,2),(2,1),(3,0)} := by decide
  have h4 : Finset.antidiagonal 4 = {(0,4),(1,3),(2,2),(3,1),(4,0)} := by decide
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [substMatrix, partialBell, substCoeff, h0, h1, h2, h3, h4, Nat.choose] <;> ring

private theorem leading_six_reduced (a : ℕ → ℤ) :
    (substMatrix a 6).map (Int.cast : ℤ → ZMod 3) =
      1 + lower (a 2) (a 3) (a 4) (a 5) (2*(a 4 : ZMod 3)+a 2*a 3) (a 3) := by
  have c3 : (3 : ZMod 3) = 0 := by decide
  have c4 : (4 : ZMod 3) = 1 := by decide
  have c5 : (5 : ZMod 3) = 2 := by decide
  have c6 : (6 : ZMod 3) = 0 := by decide
  have c10 : (10 : ZMod 3) = 1 := by decide
  have c15 : (15 : ZMod 3) = 0 := by decide
  rw [integral_rows]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.map_apply, Matrix.add_apply, Matrix.one_apply, lower] <;>
    simp [*]

/-- The entire first exceptional cube, for every sequence of integer weights. -/
theorem leading_six (a : ℕ → ℤ) :
    (substMatrix a 6 ^ 3).map (Int.cast : ℤ → ZMod 3) =
      1 + Matrix.single 5 1 ((a 2 : ZMod 3) ^ 2 * (a 3 : ZMod 3)) := by
  change (substMatrix a 6 ^ 3).map (Int.castRingHom (ZMod 3)) = _
  rw [Matrix.map_pow]
  change ((substMatrix a 6).map (Int.cast : ℤ → ZMod 3)) ^ 3 = _
  rw [leading_six_reduced, add_pow_char_of_commute 3 (Commute.one_left _), one_pow, lower_cube]

theorem off_corner (a : ℕ → ℤ) (i j : Fin 6) (off : ¬ (i = Fin.last 5 ∧ j.val = 1)) :
    (substMatrix a 6 ^ 3).map (Int.cast : ℤ → ZMod 3) i j =
      (1 : Matrix (Fin 6) (Fin 6) (ZMod 3)) i j := by
  rw [leading_six]
  fin_cases i <;> fin_cases j <;> first | exact (off ⟨rfl, rfl⟩).elim | simp [Matrix.single]

theorem corner (a : ℕ → ℤ) (j : Fin 6) (hj : j.val = 1) :
    (substMatrix a 6 ^ 3).map (Int.cast : ℤ → ZMod 3) (Fin.last 5) j =
      (a 2 : ZMod 3) ^ 2 * (a 3 : ZMod 3) := by
  have h : j = 1 := Fin.ext hj
  subst j
  rw [leading_six]
  simp [Matrix.single, Fin.last]

end EveryIntegerSubstitutionMatrixHasPThPower.PrimeThree
