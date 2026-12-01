/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import EveryIntegerSubstitutionMatrixHasPThPower.StirlingSmall
public import Mathlib.Data.Nat.Prime.Factorial
public import Mathlib.Algebra.Field.ZMod

set_option autoImplicit false

@[expose] public section

namespace EveryIntegerSubstitutionMatrixHasPThPower.StirlingSmall

/-- The entry in row two and column one detects every block of size at least three. -/
theorem ne_one (p n : ℕ) (hp : p.Prime) (hn : 3 ≤ n) :
    (stirlingMatrix n).map (Nat.cast : ℕ → ZMod p) ≠ 1 := by
  let _ : Fact p.Prime := ⟨hp⟩
  let i : Fin n := ⟨2, by omega⟩
  let j : Fin n := ⟨1, by omega⟩
  have hij : i ≠ j := by
    intro h
    have : (2 : ℕ) = 1 := congrArg Fin.val h
    contradiction
  intro h
  have e := congrFun (congrFun h i) j
  rw [Matrix.one_apply_ne hij] at e
  change ((Nat.stirlingSecond 2 1 : ℕ) : ZMod p) = 0 at e
  rw [show Nat.stirlingSecond 2 1 = 1 from rfl, Nat.cast_one] at e
  exact one_ne_zero e

/-- For blocks of size at least three the cutoff for the p-th power also gives the exact order. -/
theorem order_eq_prime_iff_pow (p n : ℕ) (hp : p.Prime) (hn : 3 ≤ n) :
    orderOf ((stirlingMatrix n).map (Nat.cast : ℕ → ZMod p)) = p ↔
      (stirlingMatrix n ^ p).map (Nat.cast : ℕ → ZMod p) = 1 := by
  let _ : Fact p.Prime := ⟨hp⟩
  rw [orderOf_eq_prime_iff, and_iff_left (ne_one p n hp hn)]
  exact (congrArg (· = 1) ((stirlingMatrix n).map_pow (Nat.castRingHom (ZMod p)) p)).symm.to_iff

/-- The odd-prime scalar in the Stirling boundary is nonzero. -/
theorem odd_scalar_ne_zero (p h : ℕ) (hp : p.Prime) (he : p = 2 * h + 1) :
    (h.factorial : ZMod p) * (-(2 : ZMod p)⁻¹) ^ h ≠ 0 := by
  let _ : Fact p.Prime := ⟨hp⟩
  have hp2 := hp.two_le
  have hf : (h.factorial : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff, hp.dvd_factorial]
    omega
  have ht : (2 : ZMod p) ≠ 0 := by
    change ((2 : ℕ) : ZMod p) ≠ 0
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  exact mul_ne_zero hf (pow_ne_zero _ (neg_ne_zero.mpr (inv_ne_zero ht)))

end EveryIntegerSubstitutionMatrixHasPThPower.StirlingSmall
