/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Combinatorics.Enumerative.Stirling
public import Mathlib.GroupTheory.OrderOfElement

set_option autoImplicit false

@[expose] public section

namespace EveryIntegerSubstitutionMatrixHasPThPower

/-- Leading square of the Stirling matrix of the second kind, indexed from zero. -/
def stirlingMatrix (n : ℕ) : Matrix (Fin n) (Fin n) ℕ :=
  Matrix.of fun i j => Nat.stirlingSecond i j

namespace StirlingSmall

private theorem map_unit (p n : ℕ) (e : stirlingMatrix n = 1) :
    (stirlingMatrix n).map (Nat.cast : ℕ → ZMod p) = 1 := by
  rw [e]
  ext i j
  by_cases h : i = j <;> simp [Matrix.map_apply, Matrix.one_apply, h]

theorem small_order (p n : ℕ) (hn1 : 1 ≤ n) (hn2 : n ≤ 2) :
    orderOf ((stirlingMatrix n).map (Nat.cast : ℕ → ZMod p)) = 1 := by
  have cases : n = 1 ∨ n = 2 := by omega
  have e : stirlingMatrix n = 1 := by
    rcases cases with rfl | rfl <;> decide
  rw [map_unit p n e, orderOf_one]

theorem square_corner (j : Fin 4) (hj : (j : ℕ) = 1) :
    (stirlingMatrix 4 ^ 2).map (Nat.cast : ℕ → ZMod 2) (Fin.last 3) j = 1 := by
  have e : j = 1 := Fin.ext hj
  subst j
  decide

end StirlingSmall

end EveryIntegerSubstitutionMatrixHasPThPower
