/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib
public import EveryIntegerSubstitutionMatrixHasPThPower.JetFlow
public import EveryIntegerSubstitutionMatrixHasPThPower.JetInterpolation
public import EveryIntegerSubstitutionMatrixHasPThPower.ColumnCriterion
public import EveryIntegerSubstitutionMatrixHasPThPower.MatrixLog

set_option autoImplicit false

/-!
# The Julia series of `f(x) = x + ∑ a_m x^m / m!`

`vectorFieldFlow v` is `exp(v d/dx)(x)`, computed coefficientwise: for `v ∈ x²ℚ⟦x⟧` the
operator `v d/dx` raises the order by one, so the coefficient of `x^m` only sees the terms
`k ≤ m` of the exponential series. A Julia series of `f` is a `v ∈ x²ℚ⟦x⟧` with
`exp(v d/dx)(x) = f`.

On the divided-power jets `(m! [x^m] g)_{m < n}`, `v d/dx` acts by the matrix
`jetDerivationMatrix (dividedCoeff v) n`. The coefficients of the flow are therefore the
first column of the exponential of that matrix. This gives uniqueness and existence of the
Julia series (one coefficient at a time), and, for `f = substSeries a`, the identities
`exp D_n = J_n` and `log J_n = D_n`, whose first column is `(v_m)_{m < n}`.
-/

@[expose] public noncomputable section

namespace EveryIntegerSubstitutionMatrixHasPThPower

/-- The series `f(x) = x + ∑_{m ≥ 2} a m · x^m / m!` over `ℚ`: its `x^m` coefficient is
`substCoeff a m / m!` for `m ≥ 1` (so `1` at `m = 1`) and `0` at `m = 0`. -/
def substSeries (a : ℕ → ℤ) : PowerSeries ℚ :=
  PowerSeries.mk fun m => if m = 0 then 0 else (substCoeff a m : ℚ) / (m.factorial : ℚ)

/-- The divided-power coefficient `v_m = m! [x^m] v`, so that `v = ∑ v_m x^m / m!`. -/
def dividedCoeff (v : PowerSeries ℚ) (m : ℕ) : ℚ :=
  (m.factorial : ℚ) * PowerSeries.coeff m v

/-- The derivation `v d/dx` of `ℚ⟦x⟧`: `g ↦ v · g'`. -/
def vectorFieldAction (v g : PowerSeries ℚ) : PowerSeries ℚ :=
  v * PowerSeries.derivative (R := ℚ) g

/-- `exp(v d/dx)(x)`, coefficientwise: `[x^m] = ∑_{k=0}^{m} [x^m] (v d/dx)^k (x) / k!`.
For `v ∈ x²ℚ⟦x⟧`, `(v d/dx)^k (x)` has order at least `k + 1`, so the omitted terms
`k > m` contribute nothing to `[x^m]` and this is the full exponential series. -/
def vectorFieldFlow (v : PowerSeries ℚ) : PowerSeries ℚ :=
  PowerSeries.mk fun m => ∑ k ∈ Finset.range (m + 1),
    PowerSeries.coeff m ((vectorFieldAction v)^[k] PowerSeries.X) / (k.factorial : ℚ)

/-- `v` is a Julia series of `f`: `v ∈ x²ℚ⟦x⟧` and `exp(v d/dx)(x) = f`. -/
def IsJuliaSeries (f v : PowerSeries ℚ) : Prop :=
  PowerSeries.coeff 0 v = 0 ∧ PowerSeries.coeff 1 v = 0 ∧ vectorFieldFlow v = f

namespace JuliaSeries

open PowerSeries Matrix IsNilpotent

/-- The divided-power jet `(m! [x^m] g)_{m < n}`. -/
def jetOf (n : ℕ) (g : PowerSeries ℚ) : Fin n → ℚ := fun i => dividedCoeff g i.val

/-- The series with prescribed divided-power coefficients. -/
def ofDivided (w : ℕ → ℚ) : PowerSeries ℚ := PowerSeries.mk fun t => w t / t.factorial

theorem dividedCoeff_ofDivided (w : ℕ → ℚ) (t : ℕ) : dividedCoeff (ofDivided w) t = w t := by
  have hf : (t.factorial : ℚ) ≠ 0 := by positivity
  rw [dividedCoeff, ofDivided, coeff_mk]
  field_simp

theorem coeff_ofDivided (w : ℕ → ℚ) (t : ℕ) : coeff t (ofDivided w) = w t / t.factorial :=
  coeff_mk _ _

theorem dividedCoeff_zero {v : PowerSeries ℚ} (v₀ : coeff 0 v = 0) : dividedCoeff v 0 = 0 := by
  simp [dividedCoeff, v₀]

theorem dividedCoeff_one {v : PowerSeries ℚ} (v₁ : coeff 1 v = 0) : dividedCoeff v 1 = 0 := by
  simp [dividedCoeff, v₁]

theorem eq_of_dividedCoeff {v w : PowerSeries ℚ} (h : ∀ m, dividedCoeff v m = dividedCoeff w m) :
    v = w := by
  ext m
  have hm := h m
  simp only [dividedCoeff] at hm
  exact mul_left_cancel₀ (by positivity) hm

/-- The column-one entries of the jet derivation matrix are the coefficients of the field. -/
theorem jet_col_one {R : Type*} [CommRing R] (w : ℕ → R) {n : ℕ} (one : 1 < n) (i : Fin n) :
    jetDerivationMatrix w n i ⟨1, one⟩ = w i.val := by
  unfold jetDerivationMatrix
  rw [Finset.sum_eq_single (i.val, 0)]
  · simp
  · intro ab hab ne
    have := Finset.HasAntidiagonal.mem_antidiagonal.mp hab
    have nz : ab.2 ≠ 0 := fun e => ne (Prod.ext (by omega) e)
    simp [nz]
  · simp

/-- `v d/dx` acts on divided-power jets by the jet derivation matrix. -/
theorem jet_action (v g : PowerSeries ℚ) (v₀ : coeff 0 v = 0) (n : ℕ) :
    jetDerivationMatrix (dividedCoeff v) n *ᵥ jetOf n g = jetOf n (vectorFieldAction v g) := by
  funext i
  rw [show jetOf n g = (fun j : Fin n => dividedCoeff g j.val) from rfl,
    jetDerivationMatrix_mulVec (dividedCoeff v) (dividedCoeff g) (dividedCoeff_zero v₀) n i]
  simp only [jetOf, dividedCoeff, vectorFieldAction, coeff_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro ab hab
  have e := Finset.HasAntidiagonal.mem_antidiagonal.mp hab
  have bin := Nat.choose_mul_factorial_mul_factorial (show ab.1 ≤ i.val by omega)
  rw [show i.val - ab.1 = ab.2 by omega] at bin
  have rat : (i.val.choose ab.1 : ℚ) * ab.1.factorial * ab.2.factorial = i.val.factorial := by
    exact_mod_cast bin
  rw [coeff_derivative, Nat.factorial_succ, ← rat]
  push_cast
  ring

theorem jet_iterate (v : PowerSeries ℚ) (v₀ : coeff 0 v = 0) (n k : ℕ) (g : PowerSeries ℚ) :
    jetDerivationMatrix (dividedCoeff v) n ^ k *ᵥ jetOf n g =
      jetOf n ((vectorFieldAction v)^[k] g) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Function.iterate_succ_apply', jet_action v _ v₀]

theorem jetOf_X {n : ℕ} (one : 1 < n) : jetOf n X = Pi.single (⟨1, one⟩ : Fin n) 1 := by
  funext i
  by_cases h : i = ⟨1, one⟩
  · subst h
    simp [jetOf, dividedCoeff, coeff_X]
  · have hv : i.val ≠ 1 := fun e => h (Fin.ext e)
    simp [jetOf, dividedCoeff, coeff_X, hv, Pi.single_eq_of_ne h]

theorem jet_pow_eq_zero (v : PowerSeries ℚ) (v₀ : coeff 0 v = 0) (v₁ : coeff 1 v = 0) (n : ℕ) :
    jetDerivationMatrix (dividedCoeff v) n ^ n = 0 :=
  Matrix.ext fun i j => matrix_pow_entry_zero_of_rank _ Fin.val
    (jetDerivationMatrix_strict _ (dividedCoeff_zero v₀) (dividedCoeff_one v₁) n) n i j
    (by have := i.isLt; omega)

/-- The flow's divided-power coefficients are the first column of `exp D_n`. -/
theorem dividedCoeff_flow (v : PowerSeries ℚ) (v₀ : coeff 0 v = 0) (v₁ : coeff 1 v = 0)
    {n : ℕ} (one : 1 < n) (i : ℕ) (hi : i < n) :
    dividedCoeff (vectorFieldFlow v) i =
      exp (jetDerivationMatrix (dividedCoeff v) n) ⟨i, hi⟩ ⟨1, one⟩ := by
  have entry (k : ℕ) :
      (jetDerivationMatrix (dividedCoeff v) n ^ k) ⟨i, hi⟩ ⟨1, one⟩ =
        dividedCoeff ((vectorFieldAction v)^[k] X) i := by
    have h := congrFun (jet_iterate v v₀ n k X) ⟨i, hi⟩
    rw [jetOf_X one, Matrix.mulVec_single_one] at h
    exact h
  have vanish (k : ℕ) (hk : i < k) :
      (jetDerivationMatrix (dividedCoeff v) n ^ k) ⟨i, hi⟩ ⟨1, one⟩ = 0 :=
    matrix_pow_entry_zero_of_rank _ Fin.val
      (jetDerivationMatrix_strict _ (dividedCoeff_zero v₀) (dividedCoeff_one v₁) n) k _ _
      (by show i < 1 + k; omega)
  have sub : Finset.range (i + 1) ⊆ Finset.range n := fun x hx =>
    Finset.mem_range.mpr (by have := Finset.mem_range.mp hx; omega)
  rw [exp_eq_sum (jet_pow_eq_zero v v₀ v₁ n), Matrix.sum_apply, ← Finset.sum_subset sub]
  · simp only [Matrix.smul_apply, smul_eq_mul, entry]
    simp only [dividedCoeff, vectorFieldFlow, coeff_mk, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    ring
  · intro k _ hk
    rw [Finset.mem_range, not_lt] at hk
    rw [Matrix.smul_apply, vanish k (by omega), smul_zero]

theorem flow_coeff_zero (v : PowerSeries ℚ) : coeff 0 (vectorFieldFlow v) = 0 := by
  simp [vectorFieldFlow]

theorem flow_coeff_one (v : PowerSeries ℚ) (v₁ : coeff 1 v = 0) :
    coeff 1 (vectorFieldFlow v) = 1 := by
  simp [vectorFieldFlow, vectorFieldAction, Finset.sum_range_succ, v₁]

/-- The flow of the zero field is `x`. -/
theorem flow_zero : vectorFieldFlow 0 = X := by
  ext m
  rw [vectorFieldFlow, coeff_mk, Finset.sum_eq_single 0]
  · simp
  · intro k _ hk
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
    rw [Function.iterate_succ_apply', vectorFieldAction, zero_mul, map_zero, zero_div]
  · simp

/-- Changing the field at index `m` changes coefficient `m` of the flow by the same amount
and leaves every earlier coefficient fixed. -/
theorem flow_difference (v w : PowerSeries ℚ) (v₀ : coeff 0 v = 0) (v₁ : coeff 1 v = 0)
    (w₀ : coeff 0 w = 0) (w₁ : coeff 1 w = 0) {m : ℕ}
    (agree : ∀ t < m, dividedCoeff v t = dividedCoeff w t) {i : ℕ} (hi : i ≤ m) :
    dividedCoeff (vectorFieldFlow v) i - dividedCoeff (vectorFieldFlow w) i =
      dividedCoeff v i - dividedCoeff w i := by
  have one : 1 < m + 2 := by omega
  rw [dividedCoeff_flow v v₀ v₁ one i (by omega), dividedCoeff_flow w w₀ w₁ one i (by omega)]
  exact jet_exponential_column_difference one _ _ (dividedCoeff_zero v₀) (dividedCoeff_one v₁)
    (dividedCoeff_zero w₀) (dividedCoeff_one w₁) agree ⟨i, by omega⟩ hi

/-- A series has at most one Julia series. -/
theorem julia_unique {f v w : PowerSeries ℚ} (hv : IsJuliaSeries f v) (hw : IsJuliaSeries f w) :
    v = w := by
  obtain ⟨v₀, v₁, hfv⟩ := hv
  obtain ⟨w₀, w₁, hfw⟩ := hw
  have key : ∀ m, ∀ t < m, dividedCoeff v t = dividedCoeff w t := by
    intro m
    induction m with
    | zero => intro t ht; omega
    | succ m ih =>
      intro t ht
      rcases (show t < m ∨ t = m by omega) with h | h
      · exact ih t h
      · rw [h]
        have hd := flow_difference v w v₀ v₁ w₀ w₁ ih (le_refl m)
        rw [hfv, hfw, sub_self] at hd
        linarith
  exact eq_of_dividedCoeff fun m => key (m + 1) m (Nat.lt_succ_self m)

/-- The divided coefficients of the successive approximations to the Julia series. At step
`k ≥ 2` the coefficient `k` is corrected so that coefficient `k` of the flow is right. -/
def approx (f : PowerSeries ℚ) : ℕ → ℕ → ℚ
  | 0 => fun _ => 0
  | k + 1 => if k < 2 then approx f k else
      Function.update (approx f k) k (approx f k k +
        (dividedCoeff f k - dividedCoeff (vectorFieldFlow (ofDivided (approx f k))) k))

theorem approx_succ (f : PowerSeries ℚ) (k : ℕ) :
    approx f (k + 1) = if k < 2 then approx f k else
      Function.update (approx f k) k (approx f k k +
        (dividedCoeff f k - dividedCoeff (vectorFieldFlow (ofDivided (approx f k))) k)) := rfl

theorem approx_low (f : PowerSeries ℚ) (k t : ℕ) (ht : t < 2) : approx f k t = 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [approx_succ]
    split_ifs with hk
    · exact ih
    · rw [Function.update_of_ne (show t ≠ k by omega)]
      exact ih

theorem approx_stable (f : PowerSeries ℚ) (k t : ℕ) (ht : t < k) :
    approx f (k + 1) t = approx f k t := by
  rw [approx_succ]
  split_ifs with hk
  · rfl
  · exact Function.update_of_ne (show t ≠ k by omega) _ _

theorem ofDivided_approx_zero (f : PowerSeries ℚ) (k : ℕ) : coeff 0 (ofDivided (approx f k)) = 0 := by
  rw [coeff_ofDivided, approx_low f k 0 (by omega), zero_div]

theorem ofDivided_approx_one (f : PowerSeries ℚ) (k : ℕ) : coeff 1 (ofDivided (approx f k)) = 0 := by
  rw [coeff_ofDivided, approx_low f k 1 (by omega), zero_div]

theorem approx_flow (f : PowerSeries ℚ) (f₀ : coeff 0 f = 0) (f₁ : coeff 1 f = 1) (k : ℕ) :
    ∀ i < k, dividedCoeff (vectorFieldFlow (ofDivided (approx f k))) i = dividedCoeff f i := by
  induction k with
  | zero => intro i hi; omega
  | succ k ih =>
    intro i hi
    by_cases hk : k < 2
    · have e : approx f (k + 1) = approx f k := by rw [approx_succ, if_pos hk]
      rw [e]
      rcases (show i < k ∨ i = k by omega) with h | h
      · exact ih i h
      · rcases (show i = 0 ∨ i = 1 by omega) with h0 | h1
        · rw [h0]
          simp [dividedCoeff, flow_coeff_zero, f₀]
        · rw [h1]
          simp [dividedCoeff, flow_coeff_one _ (ofDivided_approx_one f k), f₁]
    · have agree : ∀ t < k, dividedCoeff (ofDivided (approx f (k + 1))) t =
          dividedCoeff (ofDivided (approx f k)) t := by
        intro t ht
        rw [dividedCoeff_ofDivided, dividedCoeff_ofDivided, approx_stable f k t ht]
      have hd := flow_difference _ _ (ofDivided_approx_zero f (k + 1))
        (ofDivided_approx_one f (k + 1)) (ofDivided_approx_zero f k) (ofDivided_approx_one f k)
        agree (show i ≤ k by omega)
      rw [dividedCoeff_ofDivided, dividedCoeff_ofDivided] at hd
      rcases (show i < k ∨ i = k by omega) with h | h
      · rw [approx_stable f k i h, sub_self, sub_eq_zero] at hd
        rw [hd]
        exact ih i h
      · rw [h] at hd ⊢
        have hk' : approx f (k + 1) k = approx f k k +
            (dividedCoeff f k - dividedCoeff (vectorFieldFlow (ofDivided (approx f k))) k) := by
          rw [approx_succ, if_neg hk, Function.update_self]
        rw [hk'] at hd
        linarith

/-- Every `f ∈ x + x²ℚ⟦x⟧` has a Julia series. -/
theorem julia_exists (f : PowerSeries ℚ) (f₀ : coeff 0 f = 0) (f₁ : coeff 1 f = 1) :
    ∃ v, IsJuliaSeries f v := by
  let w : ℕ → ℚ := fun t => approx f (t + 1) t
  have stable : ∀ t k, t < k → approx f k t = w t := by
    intro t k htk
    induction k with
    | zero => omega
    | succ k ih =>
      rcases (show t < k ∨ t = k by omega) with h | h
      · rw [approx_stable f k t h, ih h]
      · subst h
        rfl
  refine ⟨ofDivided w, ?_⟩
  unfold IsJuliaSeries
  refine ⟨?_, ?_, ?_⟩
  · rw [coeff_ofDivided]
    simp [w, approx_low]
  · rw [coeff_ofDivided]
    simp [w, approx_low]
  · apply eq_of_dividedCoeff
    intro i
    have agree : ∀ t < i + 1, dividedCoeff (ofDivided w) t =
        dividedCoeff (ofDivided (approx f (i + 1))) t := by
      intro t ht
      rw [dividedCoeff_ofDivided, dividedCoeff_ofDivided, stable t (i + 1) ht]
    have w₀ : coeff 0 (ofDivided w) = 0 := by rw [coeff_ofDivided]; simp [w, approx_low]
    have w₁ : coeff 1 (ofDivided w) = 0 := by rw [coeff_ofDivided]; simp [w, approx_low]
    have hd := flow_difference _ _ w₀ w₁ (ofDivided_approx_zero f (i + 1))
      (ofDivided_approx_one f (i + 1)) agree (show i ≤ i + 1 by omega)
    rw [dividedCoeff_ofDivided, dividedCoeff_ofDivided, ← stable i (i + 1) (by omega), sub_self,
      sub_eq_zero] at hd
    rw [hd]
    exact approx_flow f f₀ f₁ (i + 1) i (by omega)

theorem substSeries_coeff_zero (a : ℕ → ℤ) : coeff 0 (substSeries a) = 0 := by
  simp [substSeries]

theorem substSeries_coeff_one (a : ℕ → ℤ) : coeff 1 (substSeries a) = 1 := by
  simp [substSeries, substCoeff]

theorem dividedCoeff_substSeries (a : ℕ → ℤ) (i : ℕ) :
    dividedCoeff (substSeries a) i = (partialBell a i 1 : ℚ) := by
  rcases i with _ | i
  · have h : partialBell a 0 1 = 0 := rfl
    simp [dividedCoeff, substSeries, h]
  · have hf : ((i + 1).factorial : ℚ) ≠ 0 := by positivity
    rw [partialBell_column_one, dividedCoeff, substSeries, coeff_mk, if_neg (Nat.add_one_ne_zero i)]
    field_simp

/-- `f = substSeries a` has exactly one Julia series. -/
theorem julia_existsUnique (a : ℕ → ℤ) : ∃! v, IsJuliaSeries (substSeries a) v := by
  obtain ⟨v, hv⟩ := julia_exists (substSeries a) (substSeries_coeff_zero a)
    (substSeries_coeff_one a)
  exact ⟨v, hv, fun w hw => julia_unique hw hv⟩

/-- The exponential of the jet derivation matrix of the Julia series is `J_n`. -/
theorem julia_exp_eq {a : ℕ → ℤ} {v : PowerSeries ℚ} (hv : IsJuliaSeries (substSeries a) v)
    {n : ℕ} (one : 1 < n) :
    exp (jetDerivationMatrix (dividedCoeff v) n) =
      (substMatrix a n).map (Int.castRingHom ℚ) := by
  obtain ⟨v₀, v₁, hf⟩ := hv
  apply jet_exponential_eq_of_column n one a _ (dividedCoeff_zero v₀) (dividedCoeff_one v₁)
  intro i
  have h := dividedCoeff_flow v v₀ v₁ one i.val i.isLt
  rw [hf, dividedCoeff_substSeries] at h
  exact h.symm

/-- The finite logarithm of `J_n` is the jet derivation matrix of the Julia series. -/
theorem julia_log_eq {a : ℕ → ℤ} {v : PowerSeries ℚ} (hv : IsJuliaSeries (substSeries a) v)
    {n : ℕ} (one : 1 < n) :
    matrixLog (substMatrix a n) = jetDerivationMatrix (dividedCoeff v) n := by
  obtain ⟨v₀, v₁, -⟩ := id hv
  have hD := jet_pow_eq_zero v v₀ v₁ n
  rw [MatrixLog.matrixLog_eq_nilEval]
  have e : (substMatrix a n).map (Int.cast : ℤ → ℚ) =
      exp (jetDerivationMatrix (dividedCoeff v) n) := by
    rw [julia_exp_eq hv one]
    rfl
  rw [e]
  exact NilpotentLog.nilEval_log_exp hD

/-- Entry `(m, 1)` of `log J_n` is the Julia coefficient `v_m`. -/
theorem julia_log_entry {a : ℕ → ℤ} {v : PowerSeries ℚ} (hv : IsJuliaSeries (substSeries a) v)
    {n : ℕ} (one : 1 < n) (i : Fin n) :
    matrixLog (substMatrix a n) i ⟨1, one⟩ = dividedCoeff v i.val := by
  rw [julia_log_eq hv one, jet_col_one]

end JuliaSeries

end EveryIntegerSubstitutionMatrixHasPThPower
