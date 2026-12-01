/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import EveryIntegerSubstitutionMatrixHasPThPower.BellSeries
import Mathlib.Tactic.FieldSimp

set_option autoImplicit false

@[expose] public noncomputable section

namespace EveryIntegerSubstitutionMatrixHasPThPower

open PowerSeries

/-- Normalized coefficient of the composition, truncated after row i. -/
def composedEntry (a b : ℕ → ℤ) (i j : ℕ) : ℤ :=
  ∑ k ∈ Finset.range (i+1), partialBell a i k * partialBell b k j

private theorem hasSubst_column_one (a : ℕ → ℤ) : HasSubst (bellColumn a 1) := by
  apply HasSubst.of_constantCoeff_zero'
  simp [← coeff_zero_eq_constantCoeff_apply, bellColumn, partialBell]

private theorem column_pow_coeff (a : ℕ → ℤ) (i k : ℕ) :
    coeff i (bellColumn a 1 ^ k) = (partialBell a i k : ℚ) / i.factorial * k.factorial := by
  rw [← bellColumn_mul_factorial, coeff_mul_C, bellColumn, coeff_mk]

private theorem coeff_subst_column (a b : ℕ → ℤ) (i j : ℕ) :
    coeff i ((bellColumn b j).subst (bellColumn a 1)) =
      (composedEntry a b i j : ℚ) / i.factorial := by
  rw [coeff_subst' (hasSubst_column_one a), finsum_eq_sum_of_support_subset _ (s := Finset.range (i+1))]
  · rw [composedEntry, Int.cast_sum, div_eq_mul_inv, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro k _
    rw [column_pow_coeff, bellColumn, coeff_mk, smul_eq_mul, Int.cast_mul]
    field_simp
  · intro k hk
    by_contra h
    have hlt : i < k := by simpa using h
    apply hk
    dsimp only
    rw [column_pow_coeff, partialBell_zero_of_lt a _ _ hlt]
    simp

private theorem first_column_composition (a b : ℕ → ℤ) :
    bellColumn (fun i => composedEntry a b i 1) 1 = (bellColumn b 1).subst (bellColumn a 1) := by
  ext i
  rw [coeff_subst_column, bellColumn, coeff_mk]
  cases i with
  | zero => simp [composedEntry, partialBell]
  | succ i =>
    rw [partialBell_column_one]
    cases i with
    | zero => simp [substCoeff, composedEntry, Finset.sum_range_succ, partialBell]
    | succ i => simp [substCoeff]

private theorem column_composition (a b : ℕ → ℤ) (j : ℕ) :
    bellColumn (fun i => composedEntry a b i 1) j = (bellColumn b j).subst (bellColumn a 1) := by
  have nonzero : C (j.factorial : ℚ) ≠ 0 := by
    intro h
    have eq := congrArg (coeff (R := ℚ) 0) h
    rw [coeff_zero_C, map_zero] at eq
    exact (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)) eq
  apply mul_right_cancel₀ nonzero
  rw [bellColumn_mul_factorial, first_column_composition, ← subst_pow (hasSubst_column_one a),
    ← bellColumn_mul_factorial, subst_mul (hasSubst_column_one a), subst_C]
  rfl

theorem partialBell_composition (a b : ℕ → ℤ) (i j : ℕ) :
    partialBell (fun n => composedEntry a b n 1) i j = composedEntry a b i j := by
  have eq := congrArg (coeff i) (column_composition a b j)
  rw [coeff_subst_column, bellColumn, coeff_mk] at eq
  exact_mod_cast (div_left_inj' (by positivity : (i.factorial : ℚ) ≠ 0)).mp eq

/-- Each finite product is itself a substitution matrix. Its new weights are
the integer coefficients in column one, consistently across truncations. -/
theorem substMatrix_mul (a b : ℕ → ℤ) (n : ℕ) :
    substMatrix a n * substMatrix b n = substMatrix (fun i => composedEntry a b i 1) n := by
  ext i j
  change (∑ k : Fin n, partialBell a i.val k.val * partialBell b k.val j.val) = _
  change _ = partialBell _ i.val j.val
  rw [partialBell_composition, composedEntry, Fin.sum_univ_eq_sum_range (fun k => partialBell a i.val k * partialBell b k j.val)]
  symm
  apply Finset.sum_subset (Finset.range_mono i.isLt)
  intro k _ hk
  have h : i.val < k := by simpa using hk
  rw [partialBell_zero_of_lt a _ _ h, zero_mul]

/-- Every positive power is a substitution by one integral sequence, uniformly
in the size of the leading block. -/
theorem substMatrix_pow_succ_exists (a : ℕ → ℤ) (k : ℕ) :
    ∃ b : ℕ → ℤ, ∀ n, substMatrix a n ^ (k+1) = substMatrix b n := by
  induction k with
  | zero => exact ⟨a, fun n => pow_one _⟩
  | succ k ih =>
    obtain ⟨b, hb⟩ := ih
    exact ⟨_, fun n => by rw [pow_succ, hb, substMatrix_mul]⟩

/-- To control every off-corner entry of a positive power, it suffices to
control column one in the rows strictly before the exceptional row. -/
theorem substMatrix_pow_off_corner_of_column (a : ℕ → ℤ) (m n k : ℕ) (hk : 0 < k) (hn : 2 ≤ n)
    (column : ∀ u : Fin (n+1), 2 ≤ u.val → u.val < n →
      (substMatrix a (n+1) ^ k).map (Int.cast : ℤ → ZMod m) u ⟨1, by omega⟩ = 0)
    (i j : Fin (n+1)) (off : ¬ (i = Fin.last n ∧ j.val = 1)) :
    (substMatrix a (n+1) ^ k).map (Int.cast : ℤ → ZMod m) i j =
      (1 : Matrix (Fin (n+1)) (Fin (n+1)) (ZMod m)) i j := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
  obtain ⟨b, hb⟩ := substMatrix_pow_succ_exists a k
  rw [hb] at column ⊢
  apply substMatrix_mod_off_corner_of_weights m n b _ i j off
  intro u lo hi
  have h := column ⟨u, by omega⟩ lo hi
  change (partialBell b u 1 : ZMod m) = 0 at h
  obtain ⟨u, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : u ≠ 0)
  simpa [partialBell_column_one, substCoeff, show u ≠ 0 by omega] using h

/-- A verified identity on a leading block handles every column-one row in
that block, uniformly in the size of the larger matrix. -/
theorem substMatrix_pow_off_corner_of_prefix (a : ℕ → ℤ) (m n k s : ℕ) (hk : 0 < k)
    (hn : 2 ≤ n) (blockIdentity : (substMatrix a s ^ k).map (Int.cast : ℤ → ZMod m) = 1)
    (tail : ∀ u : Fin (n+1), s ≤ u.val → u.val < n →
      (substMatrix a (n+1) ^ k).map (Int.cast : ℤ → ZMod m) u ⟨1, by omega⟩ = 0)
    (i j : Fin (n+1)) (off : ¬ (i = Fin.last n ∧ j.val = 1)) :
    (substMatrix a (n+1) ^ k).map (Int.cast : ℤ → ZMod m) i j =
      (1 : Matrix (Fin (n+1)) (Fin (n+1)) (ZMod m)) i j := by
  apply substMatrix_pow_off_corner_of_column a m n k hk hn _ i j off
  intro u lo hi
  by_cases h : s ≤ u.val
  · exact tail u h hi
  · obtain ⟨l, he⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
    obtain ⟨b, hb⟩ := substMatrix_pow_succ_exists a l
    have power (t : ℕ) : substMatrix a t ^ k = substMatrix b t := by rw [he, hb]
    rw [power, substMatrix_mod_eq_one_iff_weights] at blockIdentity
    have hu := blockIdentity u.val lo (by omega)
    rw [power]
    change (partialBell b u.val 1 : ZMod m) = 0
    obtain ⟨l, he⟩ := Nat.exists_eq_succ_of_ne_zero (show u.val ≠ 0 by omega)
    rw [he, partialBell_column_one, substCoeff, ite_eq_right (by omega)]
    rwa [he] at hu

/-- The existing linear-range theorem removes the first p rows from the
column-one test for a prime power of the substitution matrix. -/
theorem substMatrix_pow_prime_off_corner_of_column_tail (a : ℕ → ℤ) (p n : ℕ)
    (hp : p.Prime) (hn : 2 ≤ n)
    (tail : ∀ u : Fin (n+1), p < u.val → u.val < n →
      (substMatrix a (n+1) ^ p).map (Int.cast : ℤ → ZMod p) u ⟨1, by omega⟩ = 0)
    (i j : Fin (n+1)) (off : ¬ (i = Fin.last n ∧ j.val = 1)) :
    (substMatrix a (n+1) ^ p).map (Int.cast : ℤ → ZMod p) i j =
      (1 : Matrix (Fin (n+1)) (Fin (n+1)) (ZMod p)) i j := by
  exact substMatrix_pow_off_corner_of_prefix a p n p (p+1) hp.pos hn
    (substMatrix_pow_eq_one_linear_range p (p+1) hp a le_rfl) tail i j off

end EveryIntegerSubstitutionMatrixHasPThPower
