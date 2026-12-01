/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Algebra.BigOperators.NatAntidiagonal
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Matrix.Basic

set_option autoImplicit false

@[expose] public section

namespace EveryIntegerSubstitutionMatrixHasPThPower

/-- The substitution has linear coefficient one. The Bell recurrence uses positive indices. -/
def substCoeff (a : ℕ → ℤ) (m : ℕ) : ℤ := if m = 1 then 1 else a m

/-- Integer partial Bell polynomial. In the inductive step the block of the first
label has size `k + 1`, and the remaining labels contribute the smaller Bell entry. -/
def partialBell (a : ℕ → ℤ) : ℕ → ℕ → ℤ
  | 0, 0 => 1
  | _ + 1, 0 => 0
  | 0, _ + 1 => 0
  | i + 1, j + 1 =>
    ∑ kl ∈ Finset.antidiagonal i,
      (i.choose kl.1 : ℤ) * substCoeff a (kl.1 + 1) * partialBell a kl.2 j

/-- Leading square of the integral substitution matrix, with indices starting at zero. -/
def substMatrix (a : ℕ → ℤ) (n : ℕ) : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun i j => partialBell a i j

end EveryIntegerSubstitutionMatrixHasPThPower
