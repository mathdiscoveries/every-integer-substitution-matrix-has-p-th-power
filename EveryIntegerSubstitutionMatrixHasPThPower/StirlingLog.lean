/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib
public import EveryIntegerSubstitutionMatrixHasPThPower.JuliaSeries
public import EveryIntegerSubstitutionMatrixHasPThPower.HurwitzLinear
public import EveryIntegerSubstitutionMatrixHasPThPower.LinearRange
public import EveryIntegerSubstitutionMatrixHasPThPower.BellBoundary
public import EveryIntegerSubstitutionMatrixHasPThPower.BellSeries

set_option autoImplicit false

/-!
# The Stirling iterative logarithm (claim C6)

For `f = e^x - 1` the Julia series `v` satisfies `v(e^x - 1) = e^x v(x)`, because `v d/dx`
commutes with its own exponential. In divided-power coefficients the functional equation reads
`∑_m S(n, m) v_m = ∑_m C(n, m) v_m` for every `n`. At `n = m + 1` the coefficient of `v_m` is
`C(m+1, 2) - (m + 1) ≠ 0` for `m ≥ 3`, so `v_2 = 1` determines the solution. The equations at
`n = 4, 5` give `v_3 = -1/2` and `v_4 = 1/2`.
-/

@[expose] public noncomputable section

namespace EveryIntegerSubstitutionMatrixHasPThPower

namespace StirlingLog

open PowerSeries Matrix JuliaSeries

/-- Mathlib's substitution has the finite coefficient formula when the inner series has
constant term zero. -/
theorem coeff_subst_eq_sum {g : PowerSeries ℚ} (hg : constantCoeff g = 0) (v : PowerSeries ℚ)
    (n : ℕ) :
    coeff n (v.subst g) = ∑ j ∈ Finset.range (n + 1), coeff j v * coeff n (g ^ j) := by
  rw [coeff_subst' (HasSubst.of_constantCoeff_zero' hg),
    finsum_eq_sum_of_support_subset _ (s := Finset.range (n + 1))]
  · apply Finset.sum_congr rfl
    intro j _
    rw [smul_eq_mul]
  · intro j hj
    rw [Function.mem_support] at hj
    rw [Finset.coe_range, Set.mem_Iio]
    by_contra hjn
    apply hj
    rw [NilpotentLog.coeff_pow_eq_zero_of_lt hg (by omega), smul_zero]

theorem expSubOne_eq_substSeries : PowerSeries.exp ℚ - 1 = substSeries (fun _ => 1) := by
  ext n
  rcases n with _ | n
  · simp [substSeries, coeff_exp]
  · simp [substSeries, coeff_exp, substCoeff]

theorem coeff_expSubOne_pow (n j : ℕ) :
    coeff n ((PowerSeries.exp ℚ - 1) ^ j) =
      (partialBell (fun _ => 1) n j : ℚ) / n.factorial * j.factorial := by
  have h1 : PowerSeries.exp ℚ - 1 = bellColumn (fun _ => 1) 1 := by
    rw [expSubOne_eq_substSeries]
    ext i
    have h := dividedCoeff_substSeries (fun _ => 1) i
    rw [dividedCoeff] at h
    rw [bellColumn, coeff_mk]
    exact eq_div_of_mul_eq (by positivity) (by rw [mul_comm]; exact h)
  rw [h1, ← bellColumn_mul_factorial, coeff_mul_C, bellColumn, coeff_mk]

theorem coeff_subst_expSubOne (v : PowerSeries ℚ) (n : ℕ) :
    coeff n (v.subst (PowerSeries.exp ℚ - 1)) =
      (∑ m ∈ Finset.range (n + 1), (partialBell (fun _ => 1) n m : ℚ) * dividedCoeff v m) /
        n.factorial := by
  have hE : constantCoeff (PowerSeries.exp ℚ - 1) = 0 := by simp [constantCoeff_exp]
  rw [coeff_subst_eq_sum hE, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro m _
  rw [coeff_expSubOne_pow, dividedCoeff]
  ring

theorem coeff_exp_mul (v : PowerSeries ℚ) (n : ℕ) :
    coeff n (PowerSeries.exp ℚ * v) =
      (∑ m ∈ Finset.range (n + 1), (n.choose m : ℚ) * dividedCoeff v m) / n.factorial := by
  rw [mul_comm, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro m hm
  dsimp only
  have hmn : m ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
  have bin := Nat.choose_mul_factorial_mul_factorial hmn
  have rat : (n.choose m : ℚ) * m.factorial * (n - m).factorial = n.factorial := by
    exact_mod_cast bin
  have hC : (n.choose m : ℚ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hmn).ne'
  have hm' : (m.factorial : ℚ) ≠ 0 := by positivity
  have hnm : ((n - m).factorial : ℚ) ≠ 0 := by positivity
  rw [coeff_exp, Algebra.algebraMap_self, RingHom.id_apply, dividedCoeff, ← rat]
  field_simp

/-- The functional equation `v(e^x - 1) = e^x v(x)` in divided-power coefficients. -/
theorem fe_iff (v : PowerSeries ℚ) :
    v.subst (PowerSeries.exp ℚ - 1) = PowerSeries.exp ℚ * v ↔
      ∀ n, ∑ m ∈ Finset.range (n + 1), (partialBell (fun _ => 1) n m : ℚ) * dividedCoeff v m =
        ∑ m ∈ Finset.range (n + 1), (n.choose m : ℚ) * dividedCoeff v m := by
  constructor
  · intro h n
    have hc := congrArg (coeff n) h
    rw [coeff_subst_expSubOne, coeff_exp_mul] at hc
    have hf : (n.factorial : ℚ) ≠ 0 := by positivity
    rwa [div_left_inj' hf] at hc
  · intro h
    ext n
    rw [coeff_subst_expSubOne, coeff_exp_mul, h n]

/-- The Julia series of `e^x - 1` satisfies the functional equation: `v d/dx` commutes with
its exponential, and column one of `D_n exp(D_n) = exp(D_n) D_n` is the equation at row `n`. -/
theorem julia_fe {v : PowerSeries ℚ} (hv : IsJuliaSeries (substSeries fun _ => 1) v) (n : ℕ) :
    ∑ m ∈ Finset.range (n + 1), (partialBell (fun _ => 1) n m : ℚ) * dividedCoeff v m =
      ∑ m ∈ Finset.range (n + 1), (n.choose m : ℚ) * dividedCoeff v m := by
  obtain ⟨v₀, v₁, -⟩ := id hv
  have one : 1 < n + 2 := by omega
  obtain ⟨L, hLdef⟩ : ∃ L : Matrix (Fin (n + 2)) (Fin (n + 2)) ℚ,
      L = jetDerivationMatrix (dividedCoeff v) (n + 2) := ⟨_, rfl⟩
  have hnil : L ^ (n + 2) = 0 := by
    rw [hLdef]
    exact jet_pow_eq_zero v v₀ v₁ _
  have hS : IsNilpotent.exp L = (substMatrix (fun _ => 1) (n + 2)).map (Int.castRingHom ℚ) := by
    rw [hLdef]
    exact julia_exp_eq hv one
  have comm : L * IsNilpotent.exp L = IsNilpotent.exp L * L := by
    rw [IsNilpotent.exp_eq_sum hnil, Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro k _
    rw [Matrix.mul_smul, Matrix.smul_mul, ← pow_succ', ← pow_succ]
  have hLX : L *ᵥ jetOf (n + 2) X = jetOf (n + 2) v := by
    rw [hLdef, jet_action v X v₀]
    congr 1
    simp [vectorFieldAction]
  have hSX : IsNilpotent.exp L *ᵥ jetOf (n + 2) X = jetOf (n + 2) (PowerSeries.exp ℚ - 1) := by
    rw [jetOf_X one, Matrix.mulVec_single_one]
    funext i
    rw [expSubOne_eq_substSeries]
    show IsNilpotent.exp L i ⟨1, one⟩ = dividedCoeff (substSeries fun _ => 1) i.val
    rw [hS, dividedCoeff_substSeries]
    rfl
  have lhs : (IsNilpotent.exp L *ᵥ jetOf (n + 2) v) ⟨n, by omega⟩ =
      ∑ m ∈ Finset.range (n + 1), (partialBell (fun _ => 1) n m : ℚ) * dividedCoeff v m := by
    rw [hS]
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, jetOf, substMatrix, Matrix.of_apply,
      eq_intCast]
    rw [Fin.sum_univ_eq_sum_range
      (fun t => (partialBell (fun _ => 1) n t : ℚ) * dividedCoeff v t) (n + 2),
      Finset.sum_range_succ, partialBell_zero_of_lt _ n (n + 1) (by omega), Int.cast_zero,
      zero_mul, add_zero]
  have rhs : (L *ᵥ jetOf (n + 2) (PowerSeries.exp ℚ - 1)) ⟨n, by omega⟩ =
      ∑ m ∈ Finset.range (n + 1), (n.choose m : ℚ) * dividedCoeff v m := by
    rw [hLdef, jet_action v _ v₀]
    have hd : vectorFieldAction v (PowerSeries.exp ℚ - 1) = PowerSeries.exp ℚ * v := by
      rw [vectorFieldAction, map_sub, derivative_exp, derivative_one, sub_zero, mul_comm]
    show dividedCoeff (vectorFieldAction v (PowerSeries.exp ℚ - 1)) n = _
    have hf : (n.factorial : ℚ) ≠ 0 := by positivity
    rw [hd, dividedCoeff, coeff_exp_mul]
    field_simp
  have key : L *ᵥ jetOf (n + 2) (PowerSeries.exp ℚ - 1) =
      IsNilpotent.exp L *ᵥ jetOf (n + 2) v := by
    rw [← hSX, ← hLX, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, comm]
  rw [← lhs, ← rhs, key]

/-- The coefficient equations determine a solution from `v_0 = v_1 = 0` and `v_2`. -/
theorem fe_unique {v w : PowerSeries ℚ} (v₀ : coeff 0 v = 0) (v₁ : coeff 1 v = 0)
    (hv : ∀ n, ∑ m ∈ Finset.range (n + 1), (partialBell (fun _ => 1) n m : ℚ) * dividedCoeff v m =
      ∑ m ∈ Finset.range (n + 1), (n.choose m : ℚ) * dividedCoeff v m)
    (hv2 : dividedCoeff v 2 = 1)
    (w₀ : coeff 0 w = 0) (w₁ : coeff 1 w = 0)
    (hw : ∀ n, ∑ m ∈ Finset.range (n + 1), (partialBell (fun _ => 1) n m : ℚ) * dividedCoeff w m =
      ∑ m ∈ Finset.range (n + 1), (n.choose m : ℚ) * dividedCoeff w m)
    (hw2 : dividedCoeff w 2 = 1) : v = w := by
  have diff : ∀ n, ∑ t ∈ Finset.range (n + 1),
      ((partialBell (fun _ => 1) n t : ℚ) - (n.choose t : ℚ)) *
        (dividedCoeff v t - dividedCoeff w t) = 0 := by
    intro n
    have e1 := hv n
    have e2 := hw n
    simp only [sub_mul, mul_sub, Finset.sum_sub_distrib]
    linarith
  have key : ∀ m, ∀ t < m, dividedCoeff v t = dividedCoeff w t := by
    intro m
    induction m with
    | zero => intro t ht; omega
    | succ m ih =>
      intro t ht
      rcases (show t < m ∨ t = m by omega) with h | h
      · exact ih t h
      · rw [h]
        rcases (show m < 3 ∨ 3 ≤ m by omega) with hm | hm
        · interval_cases m
          · rw [dividedCoeff_zero v₀, dividedCoeff_zero w₀]
          · rw [dividedCoeff_one v₁, dividedCoeff_one w₁]
          · rw [hv2, hw2]
        · have hd := diff (m + 1)
          have h0 : ∑ t ∈ Finset.range m,
              ((partialBell (fun _ => 1) (m + 1) t : ℚ) - ((m + 1).choose t : ℚ)) *
                (dividedCoeff v t - dividedCoeff w t) = 0 :=
            Finset.sum_eq_zero fun t ht => by
              rw [ih t (Finset.mem_range.mp ht), sub_self, mul_zero]
          have cm : (partialBell (fun _ => 1) (m + 1) m : ℚ) - ((m + 1).choose m : ℚ) =
              ((m + 1).choose 2 : ℚ) - (m + 1) := by
            rw [partialBell_one_pair, Nat.choose_succ_self_right]
            push_cast
            ring
          have cm1 : (partialBell (fun _ => 1) (m + 1) (m + 1) : ℚ) -
              ((m + 1).choose (m + 1) : ℚ) = 0 := by
            rw [partialBell_diag, Nat.choose_self]
            simp
          rw [Finset.sum_range_succ, Finset.sum_range_succ, h0, zero_add, cm, cm1, zero_mul,
            add_zero] at hd
          have hc : m + 1 < (m + 1).choose 2 := by
            have e : (m + 1).choose 2 = m + m.choose 2 := by
              rw [Nat.choose_succ_succ', Nat.choose_one_right]
            have h3 : Nat.choose 3 2 ≤ m.choose 2 := Nat.choose_le_choose 2 hm
            have h32 : Nat.choose 3 2 = 3 := by decide
            omega
          have hne : ((m + 1).choose 2 : ℚ) - (m + 1) ≠ 0 := by
            have h' : ((m + 1 : ℕ) : ℚ) < ((m + 1).choose 2 : ℕ) := by exact_mod_cast hc
            push_cast at h'
            apply ne_of_gt
            linarith
          have := (mul_eq_zero.mp hd).resolve_left hne
          linarith
  exact eq_of_dividedCoeff fun m => key (m + 1) m (Nat.lt_succ_self m)

/-- `v_2 = a_2` for the Julia series of `substSeries a`. -/
theorem julia_dividedCoeff_two {a : ℕ → ℤ} {v : PowerSeries ℚ}
    (hv : IsJuliaSeries (substSeries a) v) : dividedCoeff v 2 = a 2 := by
  obtain ⟨v₀, v₁, hf⟩ := id hv
  have z0 : coeff 0 (0 : PowerSeries ℚ) = 0 := by simp
  have z1 : coeff 1 (0 : PowerSeries ℚ) = 0 := by simp
  have agree : ∀ t < 2, dividedCoeff v t = dividedCoeff 0 t := by
    intro t ht
    rcases (show t = 0 ∨ t = 1 by omega) with h | h
    · rw [h, dividedCoeff_zero v₀, dividedCoeff_zero z0]
    · rw [h, dividedCoeff_one v₁, dividedCoeff_one z1]
  have hd := flow_difference v 0 v₀ v₁ z0 z1 agree (le_refl 2)
  have h2 : dividedCoeff (substSeries a) 2 = a 2 := by
    rw [dividedCoeff_substSeries, partialBell_column_one a 1]
    simp [substCoeff]
  have hX : dividedCoeff X 2 = 0 := by simp [dividedCoeff, coeff_X]
  have h0 : dividedCoeff (0 : PowerSeries ℚ) 2 = 0 := by simp [dividedCoeff]
  rw [hf, flow_zero, h2, hX, h0] at hd
  linarith

/-- The displayed coefficients `x²/2 - x³/12 + x⁴/48`. -/
theorem leading {v : PowerSeries ℚ} (v₀ : coeff 0 v = 0) (v₁ : coeff 1 v = 0)
    (hv : ∀ n, ∑ m ∈ Finset.range (n + 1), (partialBell (fun _ => 1) n m : ℚ) * dividedCoeff v m =
      ∑ m ∈ Finset.range (n + 1), (n.choose m : ℚ) * dividedCoeff v m)
    (hv2 : dividedCoeff v 2 = 1) :
    coeff 2 v = 1 / 2 ∧ coeff 3 v = -1 / 12 ∧ coeff 4 v = 1 / 48 := by
  have b42 : partialBell (fun _ => 1) 4 2 = 7 := by decide +kernel
  have b43 : partialBell (fun _ => 1) 4 3 = 6 := by decide +kernel
  have b44 : partialBell (fun _ => 1) 4 4 = 1 := by decide +kernel
  have b52 : partialBell (fun _ => 1) 5 2 = 15 := by decide +kernel
  have b53 : partialBell (fun _ => 1) 5 3 = 25 := by decide +kernel
  have b54 : partialBell (fun _ => 1) 5 4 = 10 := by decide +kernel
  have b55 : partialBell (fun _ => 1) 5 5 = 1 := by decide +kernel
  have c42 : Nat.choose 4 2 = 6 := by decide
  have c43 : Nat.choose 4 3 = 4 := by decide
  have c44 : Nat.choose 4 4 = 1 := by decide
  have c52 : Nat.choose 5 2 = 10 := by decide
  have c53 : Nat.choose 5 3 = 10 := by decide
  have c54 : Nat.choose 5 4 = 5 := by decide
  have c55 : Nat.choose 5 5 = 1 := by decide
  have e4 := hv 4
  have e5 := hv 5
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, dividedCoeff_zero v₀,
    dividedCoeff_one v₁, hv2, mul_zero, zero_add, add_zero, b42, b43, b44, b52, b53, b54, b55,
    c42, c43, c44, c52, c53, c54, c55] at e4 e5
  push_cast at e4 e5
  have f2 : dividedCoeff v 2 = 2 * coeff 2 v := by
    rw [dividedCoeff, show Nat.factorial 2 = 2 by decide]
    norm_num
  have f3 : dividedCoeff v 3 = 6 * coeff 3 v := by
    rw [dividedCoeff, show Nat.factorial 3 = 6 by decide]
    norm_num
  have f4 : dividedCoeff v 4 = 24 * coeff 4 v := by
    rw [dividedCoeff, show Nat.factorial 4 = 24 by decide]
    norm_num
  rw [f2] at hv2
  rw [f3, f4] at e4 e5
  refine ⟨by linarith, by linarith, by linarith⟩

theorem julia_two_eq_one {v : PowerSeries ℚ} (hv : IsJuliaSeries (substSeries fun _ => 1) v) :
    dividedCoeff v 2 = 1 := by
  rw [julia_dividedCoeff_two hv]
  simp

/-- **C6, existence and uniqueness.** -/
theorem stirling_existsUnique :
    ∃! v : PowerSeries ℚ, coeff 0 v = 0 ∧ coeff 1 v = 0 ∧
      v.subst (PowerSeries.exp ℚ - 1) = PowerSeries.exp ℚ * v ∧ dividedCoeff v 2 = 1 := by
  obtain ⟨u, hu, -⟩ := julia_existsUnique (fun _ => 1)
  obtain ⟨u₀, u₁, -⟩ := id hu
  refine ⟨u, ⟨u₀, u₁, (fe_iff u).mpr (julia_fe hu), julia_two_eq_one hu⟩, ?_⟩
  rintro w ⟨w₀, w₁, hw, hw2⟩
  exact fe_unique w₀ w₁ ((fe_iff w).mp hw) hw2 u₀ u₁ (julia_fe hu) (julia_two_eq_one hu)

/-- **C6, identification.** A solution is the Julia series of `e^x - 1`. -/
theorem stirling_is_julia {v : PowerSeries ℚ} (v₀ : coeff 0 v = 0) (v₁ : coeff 1 v = 0)
    (hfe : v.subst (PowerSeries.exp ℚ - 1) = PowerSeries.exp ℚ * v)
    (hv2 : dividedCoeff v 2 = 1) :
    IsJuliaSeries (substSeries fun _ => 1) v := by
  obtain ⟨u, hu, -⟩ := julia_existsUnique (fun _ => 1)
  obtain ⟨u₀, u₁, -⟩ := id hu
  have e : v = u := fe_unique v₀ v₁ ((fe_iff v).mp hfe) hv2 u₀ u₁ (julia_fe hu)
    (julia_two_eq_one hu)
  rw [e]
  exact hu

end StirlingLog

end EveryIntegerSubstitutionMatrixHasPThPower
