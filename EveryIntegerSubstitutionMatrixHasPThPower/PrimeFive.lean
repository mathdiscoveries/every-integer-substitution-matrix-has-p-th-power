/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import EveryIntegerSubstitutionMatrixHasPThPower.HurwitzCorner
public import EveryIntegerSubstitutionMatrixHasPThPower.BellComposition

set_option autoImplicit false

@[expose] public section

namespace EveryIntegerSubstitutionMatrixHasPThPower.PrimeFive

/-- Below row twelve all base-five weights are at most six. The only
weight-six row in this range has vanishing first-column coefficient. -/
theorem off_corner (a : ℕ → ℤ) (i j : Fin 13) (off : ¬ (i = Fin.last 12 ∧ j.val = 1)) :
    (substMatrix a 13 ^ 5).map (Int.cast : ℤ → ZMod 5) i j =
      (1 : Matrix (Fin 13) (Fin 13) (ZMod 5)) i j := by
  apply substMatrix_pow_off_corner_of_column a 5 12 5 (by decide) (by decide) _ i j off
  intro u hu before
  have bound : ∀ v : Fin 13, hurwitzWeight 5 v.val ≤ 6 := by decide
  rcases (bound u).lt_or_eq with low | top
  · have gain : hurwitzWeight 5 u.val < hurwitzWeight 5 1 + 5 := low
    have eq := substMatrix_pow_eq_one_entry_of_weight 5 13 (by decide) a (by decide) u ⟨1,by decide⟩ gain
    exact eq.trans (Matrix.one_apply_ne (fun h => by have e := congrArg Fin.val h; change u.val=1 at e; omega))
  · exact column_zero_first_layer_before_corner 5 2 (by decide) rfl a u before top

/-- At size twelve the fifth power is the identity for every input. -/
theorem leading_twelve (a : ℕ → ℤ) :
    (substMatrix a 12 ^ 5).map (Int.cast : ℤ → ZMod 5) = 1 := by
  apply lower_block_of_last_row
  intro i j hi
  exact off_corner a i j (fun e => hi e.1)

/-- At size thirteen the two-coefficient criterion is unconditional at p=5. -/
theorem leading_thirteen_eq_one_iff (a : ℕ → ℤ) :
    (substMatrix a 13 ^ 5).map (Int.cast : ℤ → ZMod 5) = 1 ↔ (5 : ℤ) ∣ a 2*a 5 := by
  apply odd_identity_iff_dvd_of_corner (by decide : Nat.Prime 5) (h := 2) rfl
    (a 2) (a 5) _ (Fin.last 12) (1 : Fin 13) (by decide)
  · intro i j exceptional
    exact off_corner a i j (fun e => exceptional ⟨e.1,Fin.ext e.2⟩)
  · exact odd_corner_entry 5 2 (by decide) rfl a 1 rfl

end EveryIntegerSubstitutionMatrixHasPThPower.PrimeFive
