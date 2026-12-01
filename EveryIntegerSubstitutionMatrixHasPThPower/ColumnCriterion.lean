/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import EveryIntegerSubstitutionMatrixHasPThPower.LinearRange

set_option autoImplicit false
@[expose] public section

namespace EveryIntegerSubstitutionMatrixHasPThPower

/-- A partition into one nonempty block contributes exactly its block weight. -/
theorem partialBell_column_one (a : ℕ → ℤ) (i : ℕ) :
    partialBell a (i+1) 1 = substCoeff a (i+1) := by
  rw [partialBell, Finset.sum_eq_single (i, 0)]
  · simp [partialBell]
  · intro kl hkl hne
    have h := Finset.mem_antidiagonal.mp hkl
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (show kl.2 ≠ 0 by
      intro e
      exact hne (Prod.ext (by omega) e))
    rw [hk, partialBell, mul_zero]
  · simp

/-- For i > j, a j-block partition has a nonsingleton block of size at most
i-j+1. Vanishing of just these weights forces the Bell entry to vanish. -/
theorem partialBell_mod_zero_of_weights {m : ℕ} (a : ℕ → ℤ) (i j : ℕ) (hji : j < i)
    (weights : ∀ k, 2 ≤ k → k ≤ i-j+1 → (a k : ZMod m) = 0) :
    (partialBell a i j : ZMod m) = 0 := by
  induction j generalizing i with
  | zero =>
    obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
    simp [partialBell]
  | succ j ih =>
    obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
    rw [partialBell, Int.cast_sum]
    apply Finset.sum_eq_zero
    intro kl hkl
    have hsum := Finset.mem_antidiagonal.mp hkl
    rw [Int.cast_mul, Int.cast_mul]
    by_cases short : kl.2 < j
    · rw [partialBell_zero_of_lt a _ _ short, Int.cast_zero, mul_zero]
    · by_cases singleton : kl.1 = 0
      · have eq : kl.2 = i := by omega
        rw [eq, ih i (by omega) (fun k lo hi => weights k lo (by omega)), mul_zero]
      · have hk : kl.1 + 1 ≠ 1 := by omega
        rw [substCoeff, ite_eq_right hk, weights _ (by omega) (by omega), mul_zero, zero_mul]

/-- The first column of one substitution decides identity on its leading block.
This applies to arbitrary moduli and to integer weights without a bound. -/
theorem substMatrix_mod_eq_one_iff_weights (m n : ℕ) (a : ℕ → ℤ) :
    (substMatrix a n).map (Int.cast : ℤ → ZMod m) = 1 ↔
      ∀ k, 2 ≤ k → k < n → (a k : ZMod m) = 0 := by
  constructor
  · intro h k hk hn
    let i : Fin n := ⟨k, hn⟩
    let j : Fin n := ⟨1, by omega⟩
    have hne : i ≠ j := fun e => by have := congrArg Fin.val e; change k = 1 at this; omega
    have entry := congrArg (fun M : Matrix (Fin n) (Fin n) (ZMod m) => M i j) h
    rw [Matrix.one_apply_ne hne] at entry
    change (partialBell a k 1 : ZMod m) = 0 at entry
    obtain ⟨b, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    simpa [partialBell_column_one, substCoeff, show b ≠ 0 by omega] using entry
  · intro weights
    ext i j
    rcases lt_trichotomy i j with h | rfl | h
    · simp [substMatrix, Matrix.one_apply_ne h.ne, partialBell_zero_of_lt a _ _ h]
    · simp [substMatrix, partialBell_diag]
    · rw [Matrix.one_apply_ne h.ne']
      change (partialBell a i.val j.val : ZMod m) = 0
      by_cases hj : j.val = 0
      · obtain ⟨b, hb⟩ := Nat.exists_eq_succ_of_ne_zero (by have := Fin.lt_def.mp h; omega : i.val ≠ 0)
        rw [hj, hb, partialBell, Int.cast_zero]
      · exact partialBell_mod_zero_of_weights a _ _ h
          (fun k lo hi => weights k lo (by have := i.isLt; omega))

/-- If every weight before n vanishes, row n can introduce only column one. -/
theorem substMatrix_mod_off_corner_of_weights (m n : ℕ) (a : ℕ → ℤ)
    (weights : ∀ k, 2 ≤ k → k < n → (a k : ZMod m) = 0)
    (i j : Fin (n+1)) (off : ¬ (i = Fin.last n ∧ j.val = 1)) :
    (substMatrix a (n+1)).map (Int.cast : ℤ → ZMod m) i j =
      (1 : Matrix (Fin (n+1)) (Fin (n+1)) (ZMod m)) i j := by
  rcases lt_trichotomy i j with h | rfl | h
  · simp [substMatrix, Matrix.one_apply_ne h.ne, partialBell_zero_of_lt a _ _ h]
  · simp [substMatrix, partialBell_diag]
  · rw [Matrix.one_apply_ne h.ne']
    change (partialBell a i.val j.val : ZMod m) = 0
    by_cases hj : j.val = 0
    · have hi : i.val ≠ 0 := by have := Fin.lt_def.mp h; omega
      obtain ⟨b, hb⟩ := Nat.exists_eq_succ_of_ne_zero hi
      rw [hj, hb, partialBell, Int.cast_zero]
    · apply partialBell_mod_zero_of_weights a _ _ h
      intro k lo hi
      apply weights k lo
      have ht := i.isLt
      by_contra! hn
      apply off
      exact ⟨Fin.ext (by change i.val = n; omega), by omega⟩

end EveryIntegerSubstitutionMatrixHasPThPower
