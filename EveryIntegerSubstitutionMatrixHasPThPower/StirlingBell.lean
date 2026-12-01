/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import EveryIntegerSubstitutionMatrixHasPThPower.Bell
public import EveryIntegerSubstitutionMatrixHasPThPower.StirlingCutoff
public import Mathlib.Data.Nat.Choose.Sum

set_option autoImplicit false

@[expose] public section

namespace EveryIntegerSubstitutionMatrixHasPThPower

private def transform (n : ℕ) (g : ℕ → ℤ) : ℤ :=
  ∑ t ∈ Finset.antidiagonal n, (n.choose t.1 : ℤ) * g t.2

private theorem transform_succ (n : ℕ) (g : ℕ → ℤ) :
    transform (n + 1) g = transform n (fun l => g (l + 1)) + transform n g := by
  unfold transform
  rw [Finset.sum_antidiagonal_choose_succ_mul (fun _ l => g l)]
  congr 1
  apply Finset.sum_congr rfl
  intro t ht
  have he : t.1 + t.2 = n := Finset.mem_antidiagonal.mp ht
  rw [Nat.choose_symm_of_eq_add he.symm]

private theorem transform_stirling (n k : ℕ) :
    transform n (fun j => (Nat.stirlingSecond j k : ℤ)) = Nat.stirlingSecond (n + 1) (k + 1) := by
  induction n generalizing k with
  | zero => cases k <;> simp [transform, Nat.stirlingSecond]
  | succ n ih =>
    rw [transform_succ, ih]
    cases k with
    | zero =>
      simp [transform, Nat.stirlingSecond_one_right]
    | succ k =>
      have split : transform n (fun j => (Nat.stirlingSecond (j + 1) (k + 1) : ℤ)) =
          (k + 1 : ℤ) * transform n (fun j => (Nat.stirlingSecond j (k + 1) : ℤ)) +
          transform n (fun j => (Nat.stirlingSecond j k : ℤ)) := by
        unfold transform
        simp only [Nat.stirlingSecond_succ_succ, Nat.cast_add, Nat.cast_mul, Nat.cast_one]
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro t _
        ring
      rw [split, ih, ih, Nat.stirlingSecond_succ_succ (n + 1) (k + 1)]
      push_cast
      ring

/-- With all nonlinear coefficients equal to one, the integer Bell entry is the
Stirling number of the second kind in every row and column. -/
theorem partialBell_ones (i j : ℕ) :
    partialBell (fun _ => 1) i j = (Nat.stirlingSecond i j : ℤ) := by
  induction j generalizing i with
  | zero => cases i <;> rfl
  | succ j ih =>
    cases i with
    | zero => rfl
    | succ i =>
      simp only [partialBell, substCoeff, ite_self, mul_one, ih]
      exact transform_stirling i j

/-- The two independently defined families agree on every leading block. -/
theorem substMatrix_ones (n : ℕ) :
    substMatrix (fun _ => 1) n = (stirlingMatrix n).map (Nat.cast : ℕ → ℤ) := by
  ext i j
  exact partialBell_ones i j

/-- Taking the power before reducing gives identical entries for the two families. -/
theorem substMatrix_ones_pow_mod (p n k : ℕ) :
    (substMatrix (fun _ => 1) n ^ k).map (Int.cast : ℤ → ZMod p) =
    (stirlingMatrix n ^ k).map (Nat.cast : ℕ → ZMod p) := by
  rw [substMatrix_ones]
  change (((stirlingMatrix n).map (Nat.castRingHom ℤ)) ^ k).map _ = _
  rw [← Matrix.map_pow]
  ext i j
  simp [Matrix.map_apply]

/-- The two substitution assertions, specialized at all ones and adjacent sizes,
imply the Stirling cutoff at every size. -/
theorem stirling_cutoff_of_substitution {p d : ℕ} (hp : p.Prime)
    (base : (substMatrix (fun _ => 1) d ^ p).map (Int.cast : ℤ → ZMod p) = 1)
    (next_block : (substMatrix (fun _ => 1) (d + 1) ^ p).map (Int.cast : ℤ → ZMod p) = 1 ↔
      (p : ℤ) ∣ 1 * 1) (n : ℕ) :
    (stirlingMatrix n ^ p).map (Nat.cast : ℕ → ZMod p) = 1 ↔ n ≤ d := by
  rw [substMatrix_ones_pow_mod] at base next_block
  apply StirlingSmall.cutoff_of_adjacent base
  intro h
  have hdvd : (p : ℤ) ∣ 1 := by simpa using next_block.mp h
  exact hp.not_dvd_one (by exact_mod_cast hdvd)

end EveryIntegerSubstitutionMatrixHasPThPower
