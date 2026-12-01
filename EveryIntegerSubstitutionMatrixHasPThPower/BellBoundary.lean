/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import EveryIntegerSubstitutionMatrixHasPThPower.Bell
public import EveryIntegerSubstitutionMatrixHasPThPower.StirlingCutoff
public import EveryIntegerSubstitutionMatrixHasPThPower.StirlingOrder

set_option autoImplicit false

@[expose] public section

namespace EveryIntegerSubstitutionMatrixHasPThPower

/-- A partition of i labels into more than i nonempty blocks has zero weight. -/
theorem partialBell_zero_of_lt (a : ℕ → ℤ) (i j : ℕ) (h : i < j) :
    partialBell a i j = 0 := by
  induction j generalizing i with
  | zero => omega
  | succ j ih =>
    cases i with
    | zero => rfl
    | succ i =>
      rw [partialBell]
      apply Finset.sum_eq_zero
      intro kl hkl
      have he : kl.1 + kl.2 = i := Finset.mem_antidiagonal.mp hkl
      rw [ih kl.2 (by omega), mul_zero]

/-- If a leading block can differ from the identity only in its last row,
the preceding leading block is the identity. This applies to every modular power. -/
theorem lower_block_of_last_row (a : ℕ → ℤ) (p d k : ℕ)
    (off : ∀ (i j : Fin (d + 1)), i ≠ Fin.last d →
      (substMatrix a (d + 1) ^ k).map (Int.cast : ℤ → ZMod p) i j =
      (1 : Matrix (Fin (d + 1)) (Fin (d + 1)) (ZMod p)) i j) :
    (substMatrix a d ^ k).map (Int.cast : ℤ → ZMod p) = 1 := by
  let emb := Fin.castLE (Nat.le_succ d)
  have powers := StirlingSmall.principal_pow (Nat.le_succ d) (substMatrix a (d + 1))
    (fun i j h => partialBell_zero_of_lt a i j h) k
  change substMatrix a d ^ k = (substMatrix a (d + 1) ^ k).submatrix emb emb at powers
  rw [powers]
  ext i j
  have hlast : emb i ≠ Fin.last d := fun e => i.isLt.ne (congrArg Fin.val e)
  exact (off (emb i) (emb j) hlast).trans
    (congrFun (congrFun (Matrix.submatrix_one emb (Fin.castLE_injective _)) i) j)

/-- If all other entries equal those of the identity, its off-diagonal corner
alone decides equality of the entire matrix with the identity. -/
theorem identity_iff_corner_zero {d : ℕ} {R : Type*} [Zero R] [One R]
    (M : Matrix (Fin d) (Fin d) R) (r c : Fin d) (hrc : r ≠ c)
    (off : ∀ i j, ¬ (i = r ∧ j = c) → M i j = (1 : Matrix (Fin d) (Fin d) R) i j) :
    M = 1 ↔ M r c = 0 := by
  constructor
  · intro hm
    rw [hm, Matrix.one_apply_ne hrc]
  · intro hc
    ext i j
    by_cases h : i = r ∧ j = c
    · obtain ⟨rfl, rfl⟩ := h
      rwa [Matrix.one_apply_ne hrc]
    · exact off _ _ h

/-- The symbolic odd-prime boundary residue vanishes precisely under the integer
divisibility criterion, including the cases where either coefficient is zero. -/
theorem odd_residue_zero_iff_dvd (p h : ℕ) (hp : p.Prime) (he : p = 2 * h + 1)
    (x y : ℤ) :
    (h.factorial : ZMod p) * (-(2 : ZMod p)⁻¹) ^ h * (x : ZMod p) ^ (h + 1) *
      (y : ZMod p) ^ h = 0 ↔ (p : ℤ) ∣ x * y := by
  let _ : Fact p.Prime := ⟨hp⟩
  have hpos := hp.two_le
  have hn : h ≠ 0 := by omega
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_mul]
  have hs := StirlingSmall.odd_scalar_ne_zero p h hp he
  simp only [mul_eq_zero, hs, false_or, pow_eq_zero_iff hn, pow_eq_zero_iff (Nat.succ_ne_zero h)]

/-- At an odd prime, off-corner identity and the proposed corner formula give
the complete divisibility criterion. -/
theorem odd_identity_iff_dvd_of_corner {d p h : ℕ} (hp : p.Prime) (he : p = 2 * h + 1)
    (x y : ℤ) (M : Matrix (Fin d) (Fin d) (ZMod p)) (r c : Fin d) (hrc : r ≠ c)
    (off : ∀ i j, ¬ (i = r ∧ j = c) → M i j =
      (1 : Matrix (Fin d) (Fin d) (ZMod p)) i j)
    (entry : M r c = (h.factorial : ZMod p) * (-(2 : ZMod p)⁻¹) ^ h *
      (x : ZMod p) ^ (h + 1) * (y : ZMod p) ^ h) :
    M = 1 ↔ (p : ℤ) ∣ x * y := by
  rw [identity_iff_corner_zero M r c hrc off, entry]
  exact odd_residue_zero_iff_dvd p h hp he x y

end EveryIntegerSubstitutionMatrixHasPThPower
