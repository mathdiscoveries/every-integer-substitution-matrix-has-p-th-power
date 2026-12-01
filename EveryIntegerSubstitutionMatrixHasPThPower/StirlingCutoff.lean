/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import EveryIntegerSubstitutionMatrixHasPThPower.StirlingSmall

set_option autoImplicit false

@[expose] public section

namespace EveryIntegerSubstitutionMatrixHasPThPower.StirlingSmall

/-- A power of a lower triangular matrix restricts to the same power of its leading block. -/
theorem principal_pow {R : Type*} [Semiring R] {m n : ℕ} (hmn : m ≤ n)
    (A : Matrix (Fin n) (Fin n) R) (lower : ∀ i j, i < j → A i j = 0) (k : ℕ) :
    (A.submatrix (Fin.castLE hmn) (Fin.castLE hmn)) ^ k =
      (A ^ k).submatrix (Fin.castLE hmn) (Fin.castLE hmn) := by
  induction k with
  | zero =>
    simp only [pow_zero, Matrix.submatrix_one _ (Fin.castLE_injective hmn)]
  | succ k ih =>
    rw [pow_succ', pow_succ', ih]
    ext i j
    simp only [Matrix.submatrix_apply, Matrix.mul_apply]
    apply Fintype.sum_of_injective _ (Fin.castLE_injective hmn) _ _
    · intro b hb
      have hmb : m ≤ b.val := by
        by_contra! h
        exact hb ⟨⟨b.val, h⟩, rfl⟩
      have hlt : Fin.castLE hmn i < b := i.isLt.trans_le hmb
      rw [lower _ _ hlt, zero_mul]
    · intro x
      rfl

/-- Identity of a power modulo p descends along the Stirling leading blocks. -/
theorem pow_identity_of_le {p m n k : ℕ} (hmn : m ≤ n)
    (hn : (stirlingMatrix n ^ k).map (Nat.cast : ℕ → ZMod p) = 1) :
    (stirlingMatrix m ^ k).map (Nat.cast : ℕ → ZMod p) = 1 := by
  let emb := Fin.castLE hmn
  have hpow := principal_pow hmn (stirlingMatrix n)
    (fun _ _ h => Nat.stirlingSecond_eq_zero_of_lt h) k
  change stirlingMatrix m ^ k = (stirlingMatrix n ^ k).submatrix emb emb at hpow
  rw [hpow]
  change ((stirlingMatrix n ^ k).map (Nat.cast : ℕ → ZMod p)).submatrix emb emb = 1
  rw [hn, Matrix.submatrix_one emb (Fin.castLE_injective hmn)]

/-- Two adjacent block checks determine the cutoff for every size. -/
theorem cutoff_of_adjacent {p k d : ℕ}
    (base : (stirlingMatrix d ^ k).map (Nat.cast : ℕ → ZMod p) = 1)
    (next_block : (stirlingMatrix (d + 1) ^ k).map (Nat.cast : ℕ → ZMod p) ≠ 1)
    (n : ℕ) : (stirlingMatrix n ^ k).map (Nat.cast : ℕ → ZMod p) = 1 ↔ n ≤ d := by
  constructor
  · intro eqn
    by_contra! h
    exact next_block (pow_identity_of_le h eqn)
  · exact fun h => pow_identity_of_le h base

/-- At prime two the Stirling square is the identity precisely through size three. -/
theorem square_identity_iff (n : ℕ) :
    (stirlingMatrix n ^ 2).map (Nat.cast : ℕ → ZMod 2) = 1 ↔ n ≤ 3 := by
  apply cutoff_of_adjacent
  · decide
  · decide

end EveryIntegerSubstitutionMatrixHasPThPower.StirlingSmall
