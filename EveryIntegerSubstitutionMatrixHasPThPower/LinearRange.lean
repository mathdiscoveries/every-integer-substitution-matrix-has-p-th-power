/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import EveryIntegerSubstitutionMatrixHasPThPower.BellBoundary
public import Mathlib.Algebra.CharP.Lemmas
public import Mathlib.LinearAlgebra.Matrix.CharP

set_option autoImplicit false

@[expose] public section

namespace EveryIntegerSubstitutionMatrixHasPThPower

/-- On the diagonal the unique partition has only singleton blocks. -/
theorem partialBell_diag (a : ℕ → ℤ) (i : ℕ) : partialBell a i i = 1 := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [partialBell, Finset.sum_eq_single (0, i)]
    · simp [substCoeff, ih]
    · intro t ht hne
      have he : t.1 + t.2 = i := Finset.mem_antidiagonal.mp ht
      have hlt : t.2 < i := by
        by_contra! h
        apply hne
        exact Prod.ext (by omega) (by omega)
      rw [partialBell_zero_of_lt a _ _ hlt, mul_zero]
    · simp

/-- If every nonzero entry raises a natural-number rank, a length-k product
raises it by at least k. The ranks need not follow the order of the indices. -/
theorem matrix_pow_entry_zero_of_rank {R ι : Type*} [Semiring R] [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι R) (rank : ι → ℕ) (strict : ∀ i j, rank i ≤ rank j → A i j = 0)
    (k : ℕ) (i j : ι) (h : rank i < rank j + k) : (A ^ k) i j = 0 := by
  induction k generalizing i j with
  | zero =>
    rw [pow_zero, Matrix.one_apply_ne]
    exact fun e => by subst j; omega
  | succ k ih =>
    rw [pow_succ, Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro l _
    by_cases hlj : rank l ≤ rank j
    · rw [strict _ _ hlj, mul_zero]
    · rw [ih i l (by omega), zero_mul]

/-- In the first p+1 rows no p-step strict chain can begin at a positive
column, and the zeroth column of the strictly lower part is zero. -/
theorem substMatrix_pow_eq_one_linear_range (p n : ℕ) (hp : p.Prime)
    (a : ℕ → ℤ) (hn : n ≤ p + 1) :
    (substMatrix a n ^ p).map (Int.cast : ℤ → ZMod p) = 1 := by
  by_cases hz : n = 0
  · subst n
    exact Subsingleton.elim _ _
  let _ : NeZero n := ⟨hz⟩
  let _ : Fact p.Prime := ⟨hp⟩
  let M := (substMatrix a n).map (Int.cast : ℤ → ZMod p)
  let A := M - 1
  have strict (i j : Fin n) (hij : i ≤ j) : A i j = 0 := by
    rcases lt_or_eq_of_le hij with h | rfl
    · simp [A, M, Matrix.one_apply_ne h.ne, Matrix.map_apply, substMatrix,
        partialBell_zero_of_lt a _ _ h]
    · simp [A, M, Matrix.map_apply, substMatrix, partialBell_diag]
  have col_zero (i j : Fin n) (hj : j.val = 0) : A i j = 0 := by
    by_cases hi : i.val = 0
    · exact strict i j (Fin.le_def.mpr (by omega))
    · have hij : i ≠ j := fun e => hi ((congrArg Fin.val e).trans hj)
      have pe : partialBell a i.val j.val = 0 := by
        obtain ⟨b, hb⟩ := Nat.exists_eq_succ_of_ne_zero hi
        rw [hj, hb]
        rfl
      simp [A, M, Matrix.one_apply_ne hij, Matrix.map_apply, substMatrix, pe]
  have vanish : A ^ p = 0 := by
    ext i j
    by_cases hj : j.val = 0
    · obtain ⟨b, hb⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne_zero
      have exponent : A ^ p = A ^ (b + 1) := congrArg (fun k : ℕ => A ^ k) hb
      rw [exponent, pow_succ, Matrix.mul_apply]
      exact Finset.sum_eq_zero (fun l _ => by rw [col_zero l j hj, mul_zero])
    · exact matrix_pow_entry_zero_of_rank A Fin.val (fun u v h => strict u v h) p i j (by have := i.isLt; omega)
  change ((substMatrix a n) ^ p).map (Int.castRingHom (ZMod p)) = 1
  rw [Matrix.map_pow]
  change M ^ p = 1
  have decomp : M = 1 + A := by simp [A]
  rw [decomp, add_pow_char_of_commute p (Commute.one_left A), one_pow, vanish, add_zero]

end EveryIntegerSubstitutionMatrixHasPThPower
