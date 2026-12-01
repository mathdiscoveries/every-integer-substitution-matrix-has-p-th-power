/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import EveryIntegerSubstitutionMatrixHasPThPower.ColumnCriterion

set_option autoImplicit false

@[expose] public section

namespace EveryIntegerSubstitutionMatrixHasPThPower

/-- **Lemma 7 (Column one decides).** For any modulus `p`, any integer sequence `b`,
and any `n ≥ 2`, if `p` divides `b k` for all `2 ≤ k ≤ n - 1`, then:
(1) `J_n(b) ≡ I_n (mod p)`, and
(2) `J_{n+1}(b) ≡ I_{n+1} + b_n E_{n,1} (mod p)` entrywise. -/
theorem column_one_decides (p n : ℕ) (b : ℕ → ℤ) (hn : 2 ≤ n)
    (hdvd : ∀ k, 2 ≤ k → k < n → (p : ℤ) ∣ b k) :
    (substMatrix b n).map (Int.cast : ℤ → ZMod p) = 1 ∧
      ∀ i j : Fin (n + 1),
        (substMatrix b (n + 1)).map (Int.cast : ℤ → ZMod p) i j =
          (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) (ZMod p)) i j +
            if i = Fin.last n ∧ j.val = 1 then (b n : ZMod p) else 0 := by
  have weights : ∀ k, 2 ≤ k → k < n → (b k : ZMod p) = 0 := fun k hk hkn =>
    (ZMod.intCast_zmod_eq_zero_iff_dvd (b k) p).mpr (hdvd k hk hkn)
  refine ⟨(substMatrix_mod_eq_one_iff_weights p n b).mpr weights, ?_⟩
  intro i j
  by_cases hcorner : i = Fin.last n ∧ j.val = 1
  · rcases hcorner with ⟨rfl, hj⟩
    have hne : Fin.last n ≠ j := by
      intro heq
      have hval := congrArg Fin.val heq
      simp only [Fin.val_last] at hval
      omega
    rw [ite_eq_left ⟨rfl, hj⟩, Matrix.one_apply_ne hne, zero_add]
    change (partialBell b n j.val : ZMod p) = (b n : ZMod p)
    rw [hj]
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    rw [partialBell_column_one, substCoeff, ite_eq_right (by omega)]
  · rw [ite_eq_right hcorner, add_zero]
    exact substMatrix_mod_off_corner_of_weights p n b weights i j hcorner

end EveryIntegerSubstitutionMatrixHasPThPower
