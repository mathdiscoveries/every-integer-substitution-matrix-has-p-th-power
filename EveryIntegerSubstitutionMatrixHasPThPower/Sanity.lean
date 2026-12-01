/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import EveryIntegerSubstitutionMatrixHasPThPower.Basic

set_option autoImplicit false

@[expose] public section

/-!
# Sanity tests for the compared statements

Kernel-checked tests, every one a named theorem with no `sorry` and no
`native_decide` (`decide +kernel` is checked by the kernel and adds no axiom):

* non-vacuity: for each compared theorem `∀ b₁ … bₙ, C`, a theorem `∃ b₁, …, ∃ bₙ, True`
  over every binder, hypotheses included;
* definition tests: for each definition, affirmative values and a planted mutant
  it must reject;
* concrete instances of the compared statements at `p = 2, 3, 5`, proved by direct
  computation (not from the compared theorems).
-/

namespace EveryIntegerSubstitutionMatrixHasPThPower.Sanity

open EveryIntegerSubstitutionMatrixHasPThPower

/-! ## Non-vacuity witnesses -/

theorem substMatrix_pow_prime_eq_one_nonvacuous :
    ∃ p : ℕ, ∃ _ : p.Prime, ∃ _ : ℕ → ℤ, True :=
  ⟨2, Nat.prime_two, fun _ => 0, trivial⟩

theorem substMatrix_succ_pow_prime_off_corner_nonvacuous :
    ∃ p : ℕ, ∃ _ : p.Prime, ∃ _ : ℕ → ℤ, ∃ i : Fin (p.choose 2 + 2 + 1),
      ∃ j : Fin (p.choose 2 + 2 + 1), ∃ _ : ¬ (i = Fin.last (p.choose 2 + 2) ∧ (j : ℕ) = 1),
        True :=
  ⟨2, Nat.prime_two, fun _ => 0, 0, 0, by decide, trivial⟩

theorem substMatrix_succ_pow_prime_eq_one_iff_nonvacuous :
    ∃ p : ℕ, ∃ _ : p.Prime, ∃ _ : ℕ → ℤ, True :=
  ⟨3, Nat.prime_three, fun _ => 1, trivial⟩

theorem substMatrix_succ_pow_prime_corner_odd_nonvacuous :
    ∃ p : ℕ, ∃ h : ℕ, ∃ _ : p.Prime, ∃ _ : p = 2 * h + 1, ∃ _ : ℕ → ℤ,
      ∃ j : Fin (p.choose 2 + 2 + 1), ∃ _ : (j : ℕ) = 1, True :=
  ⟨3, 1, Nat.prime_three, rfl, fun _ => 1, ⟨1, by decide⟩, rfl, trivial⟩

theorem substMatrix_four_sq_corner_nonvacuous :
    ∃ _ : ℕ → ℤ, ∃ j : Fin 4, ∃ _ : (j : ℕ) = 1, True :=
  ⟨fun _ => 1, 1, rfl, trivial⟩

theorem substMatrix_four_sq_corner_mod_two_nonvacuous :
    ∃ _ : ℕ → ℤ, ∃ j : Fin 4, ∃ _ : (j : ℕ) = 1, True :=
  ⟨fun _ => 1, 1, rfl, trivial⟩

theorem stirlingMatrix_pow_prime_eq_one_iff_nonvacuous :
    ∃ p : ℕ, ∃ _ : p.Prime, ∃ n : ℕ, ∃ _ : 1 ≤ n, True :=
  ⟨2, Nat.prime_two, 1, le_refl 1, trivial⟩

theorem orderOf_stirlingMatrix_nonvacuous :
    ∃ p : ℕ, ∃ _ : p.Prime, ∃ n : ℕ, ∃ _ : 3 ≤ n, ∃ _ : n ≤ p.choose 2 + 2, True :=
  ⟨2, Nat.prime_two, 3, le_refl 3, by decide, trivial⟩

theorem orderOf_stirlingMatrix_of_le_two_nonvacuous :
    ∃ p : ℕ, ∃ _ : p.Prime, ∃ n : ℕ, ∃ _ : 1 ≤ n, ∃ _ : n ≤ 2, True :=
  ⟨2, Nat.prime_two, 1, le_refl 1, by decide, trivial⟩

theorem stirlingMatrix_succ_pow_prime_corner_odd_nonvacuous :
    ∃ p : ℕ, ∃ h : ℕ, ∃ _ : p.Prime, ∃ _ : p = 2 * h + 1,
      ∃ j : Fin (p.choose 2 + 2 + 1), ∃ _ : (j : ℕ) = 1, True :=
  ⟨3, 1, Nat.prime_three, rfl, ⟨1, by decide⟩, rfl, trivial⟩

theorem stirlingMatrix_four_sq_corner_mod_two_nonvacuous :
    ∃ j : Fin 4, ∃ _ : (j : ℕ) = 1, True :=
  ⟨1, rfl, trivial⟩

/-! ## `substCoeff`: `x_1 = 1`, `x_m = a m` for `m ≥ 2` -/

theorem substCoeff_one : substCoeff (fun _ => 7) 1 = 1 := by decide +kernel

theorem substCoeff_two : substCoeff (fun m => (m : ℤ) + 10) 2 = 12 := by decide +kernel

/-- Mutant: `x_1 = a 1` (forgetting `a_1 = 1`) is rejected. -/
theorem substCoeff_one_ne_mutant : substCoeff (fun _ => 7) 1 ≠ 7 := by decide +kernel

/-! ## `partialBell` -/

/-- Stirling values: `B_{4,2}(1,1,…) = S(4,2) = 7`. -/
theorem partialBell_stirling_four_two : partialBell (fun _ => 1) 4 2 = 7 := by
  decide +kernel

/-- `B_{5,3}(1,1,…) = S(5,3) = 25`. -/
theorem partialBell_stirling_five_three : partialBell (fun _ => 1) 5 3 = 25 := by
  decide +kernel

/-- Row sum of `S(6, ·)` is the Bell number `203`. -/
theorem partialBell_stirling_row_six_sum :
    ∑ j ∈ Finset.range 7, partialBell (fun _ => 1) 6 j = 203 := by
  decide +kernel

/-- `B_{4,2} = 4 a_3 + 3 a_2^2`, at `a m = m + 10`. -/
theorem partialBell_four_two : partialBell (fun m => (m : ℤ) + 10) 4 2 = 4 * 13 + 3 * 12 ^ 2 := by
  decide +kernel

/-- `B_{5,2} = 5 a_4 + 10 a_2 a_3`, at `a m = m + 10`. -/
theorem partialBell_five_two :
    partialBell (fun m => (m : ℤ) + 10) 5 2 = 5 * 14 + 10 * 12 * 13 := by
  decide +kernel

/-- `B_{5,3} = 10 a_3 + 15 a_2^2`, at `a m = m + 10`. -/
theorem partialBell_five_three :
    partialBell (fun m => (m : ℤ) + 10) 5 3 = 10 * 13 + 15 * 12 ^ 2 := by
  decide +kernel

/-- Mutant: `S(4,2) = 6` is rejected. -/
theorem partialBell_stirling_four_two_ne_mutant : partialBell (fun _ => 1) 4 2 ≠ 6 := by
  decide +kernel

/-- Mutant: dropping the binomial weight (`4 a_3 + a_2^2` for `B_{4,2}`) is rejected. -/
theorem partialBell_four_two_ne_mutant :
    partialBell (fun m => (m : ℤ) + 10) 4 2 ≠ 4 * 13 + 12 ^ 2 := by
  decide +kernel

/-! ## `substMatrix` -/

/-- `J_6` at `a ≡ 1` is the Stirling matrix `S_6` (independent definitions agree). -/
theorem substMatrix_one_eq_stirlingMatrix_six :
    substMatrix (fun _ => 1) 6 = (stirlingMatrix 6).map (Nat.cast : ℕ → ℤ) := by
  decide +kernel

/-- Entry `(3, 2)` of `J_4` is `B_{3,2} = 3 a_2`. -/
theorem substMatrix_four_entry : substMatrix (fun m => (m : ℤ) + 10) 4 3 2 = 3 * 12 := by
  decide +kernel

/-- C1 at `p = 2` (`d = 3`), `a ≡ 1`. -/
theorem substMatrix_three_sq_mod_two : (substMatrix (fun _ => 1) 3 ^ 2).map
    (Int.cast : ℤ → ZMod 2) = 1 := by
  decide +kernel

/-- C2 at `p = 2`, `a ≡ 1` (`2 ∤ a_2 a_2`): `J_4^2 ≢ I (mod 2)`. -/
theorem substMatrix_four_sq_mod_two_ne_one : (substMatrix (fun _ => 1) 4 ^ 2).map
    (Int.cast : ℤ → ZMod 2) ≠ 1 := by
  decide +kernel

/-- C2 at `p = 2`, `a m = m` (`2 ∣ a_2 a_2`): `J_4^2 ≡ I (mod 2)`. -/
theorem substMatrix_four_sq_mod_two_id : (substMatrix (fun m => (m : ℤ)) 4 ^ 2).map
    (Int.cast : ℤ → ZMod 2) = 1 := by
  decide +kernel

/-- C3 at `p = 2` over `ℤ`, `a m = m + 10`: `(J^2)(3,1) = 2 a_3 + 3 a_2^2`. -/
theorem substMatrix_four_sq_corner_example :
    (substMatrix (fun m => (m : ℤ) + 10) 4 ^ 2) 3 1 = 2 * 13 + 3 * 12 ^ 2 := by
  decide +kernel

/-- C1 at `p = 3` (`d = 5`), `a m = m + 10`. -/
theorem substMatrix_five_cube_mod_three :
    (substMatrix (fun m => (m : ℤ) + 10) 5 ^ 3).map (Int.cast : ℤ → ZMod 3) = 1 := by
  decide +kernel

/-- C2 at `p = 3`, `a m = m` (`3 ∣ a_2 a_3 = 6`): `J_6^3 ≡ I (mod 3)`. -/
theorem substMatrix_six_cube_mod_three_id :
    (substMatrix (fun m => (m : ℤ)) 6 ^ 3).map (Int.cast : ℤ → ZMod 3) = 1 := by
  decide +kernel

/-- C2 at `p = 3`, `a ≡ 1` (`3 ∤ a_2 a_3`): `J_6^3 ≢ I (mod 3)`. -/
theorem substMatrix_six_cube_mod_three_ne_one :
    (substMatrix (fun _ => 1) 6 ^ 3).map (Int.cast : ℤ → ZMod 3) ≠ 1 := by
  decide +kernel

/-- C3 at `p = 3` (`h = 1`), `a ≡ 1`: `(J^3)(5,1) ≡ 1! · (-1/2) ≡ 1 (mod 3)`. -/
theorem substMatrix_six_cube_corner_mod_three :
    (substMatrix (fun _ => 1) 6 ^ 3).map (Int.cast : ℤ → ZMod 3) 5 1 =
      (Nat.factorial 1 : ZMod 3) * (-(2 : ZMod 3)⁻¹) ^ 1 := by
  decide +kernel

/-- C1 at `p = 5` (`d = 12`), `a m = m + 10`. -/
theorem substMatrix_twelve_pow_five_mod_five :
    (substMatrix (fun m => (m : ℤ) + 10) 12 ^ 5).map (Int.cast : ℤ → ZMod 5) = 1 := by
  decide +kernel

/-! ## `stirlingMatrix` -/

theorem stirlingMatrix_five_entry : stirlingMatrix 5 4 2 = 7 := by decide +kernel

/-- Mutant: `S(4,2) = 6` is rejected. -/
theorem stirlingMatrix_five_entry_ne_mutant : stirlingMatrix 5 4 2 ≠ 6 := by decide +kernel

/-- C5 at `p = 3` (`d = 5`): `S_5^3 ≡ I (mod 3)`. -/
theorem stirlingMatrix_five_cube_mod_three :
    (stirlingMatrix 5 ^ 3).map (Nat.cast : ℕ → ZMod 3) = 1 := by
  decide +kernel

/-- C5 at `p = 3`: `S_6^3 ≢ I (mod 3)`. -/
theorem stirlingMatrix_six_cube_mod_three_ne_one :
    (stirlingMatrix 6 ^ 3).map (Nat.cast : ℕ → ZMod 3) ≠ 1 := by
  decide +kernel

/-- C5 at `p = 5` (`d = 12`): `S_12^5 ≡ I (mod 5)`. -/
theorem stirlingMatrix_twelve_pow_five_mod_five :
    (stirlingMatrix 12 ^ 5).map (Nat.cast : ℕ → ZMod 5) = 1 := by
  decide +kernel

/-- C5 at `p = 5`: `S_13^5 ≢ I (mod 5)`. -/
theorem stirlingMatrix_thirteen_pow_five_mod_five_ne_one :
    (stirlingMatrix 13 ^ 5).map (Nat.cast : ℕ → ZMod 5) ≠ 1 := by
  decide +kernel

/-- C5 order at `p = 3`, `n = 3`: `S_3 ≢ I (mod 3)`, so its order is not `1`. -/
theorem stirlingMatrix_three_mod_three_ne_one :
    (stirlingMatrix 3).map (Nat.cast : ℕ → ZMod 3) ≠ 1 := by
  decide +kernel

/-- C5 order at `n = 2`: `S_2 ≡ I (mod 3)`. -/
theorem stirlingMatrix_two_mod_three_eq_one :
    (stirlingMatrix 2).map (Nat.cast : ℕ → ZMod 3) = 1 := by
  decide +kernel

/-- C5 corner at `p = 2`: `(S^2)(3,1) ≡ 1 (mod 2)`. -/
theorem stirlingMatrix_four_sq_corner_mod_two_example :
    (stirlingMatrix 4 ^ 2).map (Nat.cast : ℕ → ZMod 2) 3 1 = 1 := by
  decide +kernel

/-! ## Non-vacuity witnesses for C0, C4 and C6 -/

theorem unitriangular_pow_eq_one_iff_matrixLog_nonvacuous :
    ∃ p : ℕ, ∃ _ : p.Prime, ∃ n : ℕ, ∃ _ : 1 ≤ n, ∃ U : Matrix (Fin n) (Fin n) ℤ,
      ∃ _ : ∀ i j : Fin n, i < j → U i j = 0, ∃ _ : ∀ i : Fin n, U i i = 1, ∃ _ : ℕ, True :=
  ⟨2, Nat.prime_two, 2, by decide, 1, fun _ _ h => Matrix.one_apply_ne (ne_of_lt h),
    fun i => Matrix.one_apply_eq i, 0, trivial⟩

theorem juliaSeries_coeff_padic_nonvacuous :
    ∃ p : ℕ, ∃ _ : p.Prime, ∃ _ : ℕ → ℤ, True :=
  ⟨2, Nat.prime_two, fun _ => 1, trivial⟩

theorem stirling_iterativeLog_padic_nonvacuous :
    ∃ p : ℕ, ∃ _ : p.Prime, True :=
  ⟨3, Nat.prime_three, trivial⟩

/-! ## `IsPIntegral`: membership in `ℤ_(p)` -/

/-- `1/3 ∈ ℤ_(2)`. -/
theorem isPIntegral_two_one_third : IsPIntegral 2 (1 / 3) :=
  (PIntegral.iff_exists_div Nat.prime_two _).mpr ⟨1, 3, by norm_num, by norm_num⟩

/-- Mutant: `1/2 ∈ ℤ_(2)` is rejected. -/
theorem isPIntegral_two_half_ne_mutant : ¬ IsPIntegral 2 (1 / 2) := by
  intro h
  have h1 := PIntegral.int_dvd Nat.prime_two 1 (by simpa using h)
  norm_num at h1

/-! ## `matrixLog`: the truncated logarithm `∑_{1 ≤ k < n} (-1)^(k+1) (U - I)^k / k` -/

/-- `log [[1, 0], [1, 1]] = [[0, 0], [1, 0]]` (the series stops at `k = 1` for `n = 2`). -/
theorem matrixLog_two_example :
    matrixLog !![(1 : ℤ), 0; 1, 1] = !![(0 : ℚ), 0; 1, 0] := by
  have h : Finset.Ico 1 2 = {1} := by
    ext x
    simp only [Finset.mem_Ico, Finset.mem_singleton]
    omega
  rw [matrixLog, h, Finset.sum_singleton]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.one_apply]

/-- `log [[1, 0, 0], [2, 1, 0], [0, 2, 1]]` has corner entry `2·2 · (-1/2) = -2`. -/
theorem matrixLog_three_corner :
    matrixLog !![(1 : ℤ), 0, 0; 2, 1, 0; 0, 2, 1] 2 0 = -2 := by
  have h : Finset.Ico 1 3 = {1, 2} := by
    ext x
    simp only [Finset.mem_Ico, Finset.mem_insert, Finset.mem_singleton]
    omega
  rw [matrixLog, h, Finset.sum_pair (by norm_num)]
  simp [Matrix.one_apply, sq, Matrix.mul_apply, Fin.sum_univ_three]
  norm_num

/-- Mutant: the logarithm of a nontrivial unitriangular matrix is not zero. -/
theorem matrixLog_two_example_ne_mutant : matrixLog !![(1 : ℤ), 0; 1, 1] ≠ 0 := by
  rw [matrixLog_two_example]
  intro h
  have h1 := congrFun (congrFun h 1) 0
  simp at h1

/-! ## `substSeries`: `f(x) = x + ∑_{m ≥ 2} a m · x^m / m!` -/

theorem substSeries_coeff_one_example : PowerSeries.coeff 1 (substSeries fun _ => 7) = 1 := by
  rw [substSeries, PowerSeries.coeff_mk, if_neg one_ne_zero]
  norm_num [substCoeff]

theorem substSeries_coeff_two_example :
    PowerSeries.coeff 2 (substSeries fun m => (m : ℤ) + 10) = 6 := by
  rw [substSeries, PowerSeries.coeff_mk, if_neg two_ne_zero]
  norm_num [substCoeff, Nat.factorial_two]

/-- Mutant: forgetting the `1/m!` weight (`f_2 = a 2 = 12`) is rejected. -/
theorem substSeries_coeff_two_ne_mutant :
    PowerSeries.coeff 2 (substSeries fun m => (m : ℤ) + 10) ≠ 12 := by
  rw [substSeries_coeff_two_example]
  norm_num

/-! ## `dividedCoeff`: `v_m = m! · [x^m] v` -/

theorem dividedCoeff_X_sq : dividedCoeff (PowerSeries.X ^ 2) 2 = 2 := by
  simp [dividedCoeff, PowerSeries.coeff_X_pow, Nat.factorial_two]

/-- Mutant: reading the plain coefficient (`1`) instead of `2! · 1` is rejected. -/
theorem dividedCoeff_X_sq_ne_mutant : dividedCoeff (PowerSeries.X ^ 2) 2 ≠ 1 := by
  rw [dividedCoeff_X_sq]
  norm_num

/-! ## `vectorFieldAction`: `g ↦ v · g'` -/

theorem vectorFieldAction_X_example :
    vectorFieldAction (PowerSeries.X ^ 2) PowerSeries.X = PowerSeries.X ^ 2 := by
  simp [vectorFieldAction]

/-- Mutant: the zero field does not fix `x` (the action is `v · g'`, not `g + v · g'`). -/
theorem vectorFieldAction_zero_ne_mutant :
    vectorFieldAction 0 PowerSeries.X ≠ PowerSeries.X := by
  intro h
  have h1 := congrArg (PowerSeries.coeff 1) h
  simp [vectorFieldAction] at h1

/-! ## `vectorFieldFlow`: `∑_k (v·∂)^k x / k!`, read coefficientwise -/

theorem vectorFieldFlow_zero_example : vectorFieldFlow 0 = PowerSeries.X :=
  JuliaSeries.flow_zero

/-- Mutant: a nonzero field `x²` does not have the identity flow (its coefficient `2` moves). -/
theorem vectorFieldFlow_sq_ne_mutant : vectorFieldFlow (PowerSeries.X ^ 2) ≠ PowerSeries.X := by
  intro h
  have hd := JuliaSeries.flow_difference (PowerSeries.X ^ 2) 0
    (by simp [PowerSeries.coeff_X_pow]) (by simp [PowerSeries.coeff_X_pow]) (by simp) (by simp)
    (m := 2) (fun t ht => by
      interval_cases t <;> simp [dividedCoeff, PowerSeries.coeff_X_pow]) (i := 2) le_rfl
  rw [h, JuliaSeries.flow_zero, sub_self] at hd
  norm_num [dividedCoeff, PowerSeries.coeff_X_pow] at hd

/-! ## `IsJuliaSeries` -/

/-- The identity series `x` has Julia series `0`. -/
theorem isJuliaSeries_X_zero : IsJuliaSeries PowerSeries.X 0 := by
  unfold IsJuliaSeries
  exact ⟨by simp, by simp, JuliaSeries.flow_zero⟩

/-- Mutant: a field with a linear term is rejected (`v ∈ x²ℚ⟦x⟧`). -/
theorem isJuliaSeries_X_X_ne_mutant : ¬ IsJuliaSeries PowerSeries.X PowerSeries.X := by
  intro h
  unfold IsJuliaSeries at h
  simp at h

/-! ## Concrete instances and mutants for C0, C4 and C6 -/

/-- C0 at `p = 2`, `m = 0`, `U = [[1, 0], [2, 1]]`: `U^2 ≡ I (mod 2)` and
`2^0 · log U = [[0, 0], [2, 0]]` is `2`-integral (computed from the definition of `matrixLog`). -/
theorem unitriangular_two_log_example :
    (!![(1 : ℤ), 0; 2, 1] ^ 2 ^ (0 + 1)).map (Int.cast : ℤ → ZMod 2) = 1 ∧
      ∀ i j : Fin 2, IsPIntegral 2 ((2 : ℚ) ^ 0 * matrixLog !![(1 : ℤ), 0; 2, 1] i j) := by
  refine ⟨by decide +kernel, ?_⟩
  have h : Finset.Ico 1 2 = {1} := by
    ext x
    simp only [Finset.mem_Ico, Finset.mem_singleton]
    omega
  intro i j
  refine (PIntegral.iff_exists_div Nat.prime_two _).mpr ⟨!![(0 : ℤ), 0; 2, 0] i j, 1, by norm_num, ?_⟩
  rw [matrixLog, h, Finset.sum_singleton]
  fin_cases i <;> fin_cases j <;> simp [Matrix.one_apply]

/-- Mutant: the criterion with `U^(p^m)` in place of `U^(p^(m+1))` fails at `p = 3`, `m = 0`,
`U = [[1, 0], [1, 1]]`: `log U = U - I` is `3`-integral but `U ≢ I (mod 3)`. -/
theorem unitriangular_exponent_mutant :
    ¬ ((!![(1 : ℤ), 0; 1, 1] ^ 3 ^ 0).map (Int.cast : ℤ → ZMod 3) = 1 ↔
      ∀ i j : Fin 2, IsPIntegral 3 ((3 : ℚ) ^ 0 * matrixLog !![(1 : ℤ), 0; 1, 1] i j)) := by
  intro h
  have hint : ∀ i j : Fin 2,
      IsPIntegral 3 ((3 : ℚ) ^ 0 * matrixLog !![(1 : ℤ), 0; 1, 1] i j) := by
    intro i j
    rw [matrixLog_two_example, pow_zero, one_mul]
    exact (PIntegral.iff_exists_div Nat.prime_three _).mpr ⟨!![(0 : ℤ), 0; 1, 0] i j, 1, by norm_num, by
      fin_cases i <;> fin_cases j <;> simp⟩
  have hl := h.mpr hint
  revert hl
  decide +kernel

/-- Mutant: "`v_d ∈ ℤ_(p)` for every integer sequence" is false; at `p = 2` and all `a_k = 1`,
C4(c) makes `v_3 ∈ ℤ_(2)` equivalent to `2 ∣ 1`. -/
theorem juliaSeries_top_integral_mutant :
    ¬ ∀ a : ℕ → ℤ, ∀ v : PowerSeries ℚ, IsJuliaSeries (substSeries a) v →
      IsPIntegral 2 (dividedCoeff v (Nat.choose 2 2 + 2)) := by
  intro h
  obtain ⟨⟨v, hv, -⟩, H⟩ := juliaSeries_coeff_padic 2 Nat.prime_two fun _ => 1
  obtain ⟨-, -, -, hiff, -⟩ := H v hv
  have h2 := hiff.mp (h _ v hv)
  norm_num at h2

/-- C6 has teeth: the Stirling coefficient `v_d` is never `p`-integral. -/
theorem stirling_top_not_integral (p : ℕ) (hp : p.Prime) (v : PowerSeries ℚ)
    (v₀ : PowerSeries.coeff 0 v = 0) (v₁ : PowerSeries.coeff 1 v = 0)
    (hfe : PowerSeries.subst (PowerSeries.exp ℚ - 1) v = PowerSeries.exp ℚ * v)
    (hv2 : dividedCoeff v 2 = 1) :
    ¬ IsPIntegral p (dividedCoeff v (p.choose 2 + 2)) := by
  intro h
  have hval := ((stirling_iterativeLog_padic p hp).2 v v₀ v₁ hfe hv2).2.2.2.2.2
  have hnn := PIntegral.padicValRat_nonneg hp h
  rw [hval] at hnn
  norm_num at hnn

end EveryIntegerSubstitutionMatrixHasPThPower.Sanity
