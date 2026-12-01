/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import EveryIntegerSubstitutionMatrixHasPThPower.BellSeries
public import Mathlib.Data.Nat.Choose.Lucas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

set_option autoImplicit false

@[expose] public section

namespace EveryIntegerSubstitutionMatrixHasPThPower

open PowerSeries

/-- Marking one of the blocks expresses a Bell entry as a product of two
exponential generating series. Unlike the defining recurrence, the binomial
coefficient here chooses from all i labels. -/
theorem partialBell_mark_block (a : ℕ → ℤ) (i j : ℕ) :
    ((j+1 : ℕ) : ℤ) * partialBell a i (j+1) =
      ∑ kl ∈ Finset.antidiagonal i,
        (i.choose kl.1 : ℤ) * partialBell a kl.1 1 * partialBell a kl.2 j := by
  have nonzero : C (j.factorial : ℚ) ≠ 0 := by
    intro h
    have e := congrArg (coeff (R := ℚ) 0) h
    rw [coeff_zero_C, map_zero] at e
    exact (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)) e
  have marked : bellColumn a (j+1) * C ((j+1 : ℕ) : ℚ) = bellColumn a 1 * bellColumn a j := by
    apply mul_right_cancel₀ nonzero
    rw [mul_assoc, ← map_mul, ← Nat.cast_mul, ← Nat.factorial_succ, bellColumn_mul_factorial,
      mul_assoc, bellColumn_mul_factorial, pow_succ']
  have co := congrArg (coeff i) marked
  rw [coeff_mul_C, coeff_mul] at co
  simp only [bellColumn, coeff_mk] at co
  have rational : (((j+1 : ℕ) : ℚ) * (partialBell a i (j+1) : ℚ)) =
      ∑ kl ∈ Finset.antidiagonal i,
        (i.choose kl.1 : ℚ) * (partialBell a kl.1 1 : ℚ) * (partialBell a kl.2 j : ℚ) := by
    calc
      _ = ((partialBell a i (j+1) : ℚ) / i.factorial * (j+1 : ℕ)) * i.factorial := by
        field_simp
      _ = _ := by
        rw [co, Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro kl hkl
        have s := Finset.mem_antidiagonal.mp hkl
        have hc := Nat.choose_mul_factorial_mul_factorial (show kl.1 ≤ i by omega)
        rw [show i - kl.1 = kl.2 by omega] at hc
        have hc' : (i.choose kl.1 : ℚ) * kl.1.factorial * kl.2.factorial = i.factorial := by
          exact_mod_cast hc
        field_simp
        linear_combination -(partialBell a kl.1 1 : ℚ) * (partialBell a kl.2 j : ℚ) * hc'
  exact_mod_cast rational

/-- In the first two base-p bands, a column below p can cross from j to p+r
only if j ≤ r+1. This holds for arbitrary integer weights. -/
theorem partialBell_digit_crossing (p : ℕ) (hp : p.Prime) (a : ℕ → ℤ) (j r : ℕ)
    (hj : j < p) (hr : r+1 < j) : (partialBell a (p+r) j : ZMod p) = 0 := by
  let _ : Fact p.Prime := ⟨hp⟩
  induction j generalizing r with
  | zero => omega
  | succ j ih =>
    have marked := congrArg (Int.cast : ℤ → ZMod p) (partialBell_mark_block a (p+r) j)
    push_cast at marked
    have unit : ((j+1 : ℕ) : ZMod p) ≠ 0 := by
      exact fun h => Nat.not_dvd_of_pos_of_lt (by omega) hj ((ZMod.natCast_eq_zero_iff (j+1) p).1 h)
    apply (mul_eq_zero.mp (marked.trans ?_)).resolve_left (by exact_mod_cast unit)
    apply Finset.sum_eq_zero
    intro kl hkl
    have s := Finset.mem_antidiagonal.mp hkl
    by_cases hl : p ≤ kl.1
    · rw [partialBell_zero_of_lt a kl.2 j (by omega)]
      simp
    · by_cases low : kl.1 ≤ r
      · by_cases hz : kl.1 = 0
        · rw [hz]
          simp [partialBell]
        · have eq : kl.2 = p + (r-kl.1) := by omega
          rw [eq, ih (r-kl.1) (by omega) (by omega)]
          simp
      · have lucas := Choose.choose_modEq_choose_mod_mul_choose_div_nat
            (p := p) (n := p+r) (k := kl.1)
        have rem : (p+r) % p = r := by
          rw [Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
        rw [rem, Nat.mod_eq_of_lt (by omega : kl.1 < p), Nat.choose_eq_zero_of_lt (show r < kl.1 by omega),
          zero_mul] at lucas
        have van : ((p+r).choose kl.1 : ZMod p) = 0 :=
          (ZMod.natCast_eq_zero_iff _ _).2 (Nat.modEq_zero_iff_dvd.mp lucas)
        rw [van, zero_mul, zero_mul]

/-- For rows below 2p-1, subtract p-2 from ranks after the base-p boundary.
The crossing lemma makes every nonzero entry of J-I raise this rank. -/
theorem substMatrix_pow_eq_one_two_digit_range (p n : ℕ) (hp : p.Prime) (a : ℕ → ℤ)
    (hn : n ≤ 2*p-1) : (substMatrix a n ^ p).map (Int.cast : ℤ → ZMod p) = 1 := by
  by_cases hz : n = 0
  · subst n
    exact Subsingleton.elim _ _
  let _ : NeZero n := ⟨hz⟩
  let _ : Fact p.Prime := ⟨hp⟩
  let M := (substMatrix a n).map (Int.cast : ℤ → ZMod p)
  let A := M - 1
  let rank (i : Fin n) := if i.val < p then max 1 i.val else i.val - (p-2)
  have hp2 := hp.two_le
  have strict (i j : Fin n) (h : rank i ≤ rank j) : A i j = 0 := by
    rcases lt_trichotomy i j with hij | rfl | hij
    · simp [A, M, Matrix.one_apply_ne hij.ne, Matrix.map_apply, substMatrix,
        partialBell_zero_of_lt a _ _ hij]
    · simp [A, M, Matrix.map_apply, substMatrix, partialBell_diag]
    · have hlt : j.val < i.val := hij
      have vanish : (partialBell a i.val j.val : ZMod p) = 0 := by
        by_cases z : j.val = 0
        · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (show i.val ≠ 0 by omega)
          rw [z, hk, partialBell, Int.cast_zero]
        · have cross : p ≤ i.val ∧ j.val < p := by
            dsimp [rank] at h
            split_ifs at h <;> omega
          have eq : i.val = p+(i.val-p) := by omega
          rw [eq]
          apply partialBell_digit_crossing p hp a _ _ cross.2
          have rankEq : i.val - (p-2) ≤ max 1 j.val := by
            simpa only [rank, Nat.not_lt.mpr cross.1, cross.2, ↓reduceIte] using h
          omega
      simpa [A, M, Matrix.one_apply_ne hij.ne', Matrix.map_apply, substMatrix] using vanish
  have nil : A ^ p = 0 := by
    ext i j
    apply matrix_pow_entry_zero_of_rank A rank strict
    have hi := i.isLt
    dsimp [rank]
    split_ifs <;> omega
  change (substMatrix a n ^ p).map (Int.castRingHom (ZMod p)) = 1
  rw [Matrix.map_pow]
  change M ^ p = 1
  have decomp : M = 1 + A := by simp [A]
  rw [decomp, add_pow_char_of_commute p (Commute.one_left A), one_pow, nil, add_zero]

end EveryIntegerSubstitutionMatrixHasPThPower
