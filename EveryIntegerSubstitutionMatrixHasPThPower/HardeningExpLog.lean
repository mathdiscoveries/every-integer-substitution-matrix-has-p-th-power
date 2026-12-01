/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import EveryIntegerSubstitutionMatrixHasPThPower.HardeningIntegralJet
public import Mathlib.RingTheory.PowerSeries.Derivative
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.RingTheory.PowerSeries.Substitution
public import Mathlib.Data.Nat.Digits.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

set_option autoImplicit false

@[expose] public noncomputable section

namespace EveryIntegerSubstitutionMatrixHasPThPower

open PowerSeries

/-- Finite rational logarithm `log U = ∑_{k=1}^{n-1} (-1)^(k-1) (U - I)^k / k` of an `n × n`
rational matrix. For lower unitriangular `U`, `(U - I)^n = 0`, so this is the exact inverse
of `IsNilpotent.exp`. -/
def matLog {n : ℕ} (U : Matrix (Fin n) (Fin n) ℚ) : Matrix (Fin n) (Fin n) ℚ :=
  ∑ k ∈ Finset.Ico 1 n, (((-1 : ℚ) ^ (k - 1)) / (k : ℚ)) • (U - 1) ^ k

/-- Formal exponential power series `∑ x^k / k!` over `ℚ`. -/
private def expSeries : PowerSeries ℚ :=
  PowerSeries.mk fun k => ((k.factorial : ℚ))⁻¹

/-- Formal logarithm power series `∑_{k ≥ 1} (-1)^(k-1) x^k / k` over `ℚ`. -/
private def logSeries : PowerSeries ℚ :=
  PowerSeries.mk fun k => if k = 0 then 0 else ((-1 : ℚ) ^ (k - 1)) / (k : ℚ)

private theorem derivative_expSeries : derivative expSeries = expSeries := by
  ext k
  rw [coeff_derivative, expSeries, coeff_mk, coeff_mk, Nat.factorial_succ]
  push_cast
  field_simp

private theorem constantCoeff_expSeries : constantCoeff expSeries = 1 := by
  simp [← coeff_zero_eq_constantCoeff_apply, expSeries]

private theorem constantCoeff_logSeries : constantCoeff logSeries = 0 := by
  simp [← coeff_zero_eq_constantCoeff_apply, logSeries]

private theorem one_add_X_mul_derivative_logSeries :
    (1 + PowerSeries.X) * derivative logSeries = 1 := by
  ext k
  rw [add_mul, one_mul, map_add]
  cases k with
  | zero =>
    rw [coeff_zero_X_mul, add_zero]
    simp [coeff_derivative, logSeries]
  | succ k =>
    rw [coeff_succ_X_mul, coeff_derivative, coeff_derivative, logSeries, coeff_mk, coeff_mk]
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    have hk1 : ((k + 1 : ℕ) : ℚ) ≠ 0 := by positivity
    have hk2 : ((k + 2 : ℕ) : ℚ) ≠ 0 := by positivity
    rw [show (1 : PowerSeries ℚ).coeff (k + 1) = 0 by simp]
    rw [pow_succ]
    push_cast
    field_simp [hk1, hk2]
    ring

private theorem derivative_subst_aux (f g : PowerSeries ℚ) (hg : constantCoeff g = 0) :
    derivative (f.subst g) = (derivative f).subst g * derivative g := by
  have hsub : HasSubst g := HasSubst.of_constantCoeff_zero' hg
  ext n
  have hcoeff_pow_zero : ∀ k, n + 1 < k → coeff (n + 1) (g ^ k) = 0 := by
    intro k hk
    have hord : ∀ m, (∀ j < m, coeff j (g ^ m) = 0) := by
      intro m
      induction m with
      | zero => intro j hj; omega
      | succ m ih =>
        intro j hj
        rw [pow_succ, coeff_mul]
        apply Finset.sum_eq_zero
        intro ab hab
        have hsum := Finset.HasAntidiagonal.mem_antidiagonal.mp hab
        by_cases hb : ab.2 = 0
        · rw [hb, coeff_zero_eq_constantCoeff_apply, hg, mul_zero]
        · rw [ih ab.1 (by omega), zero_mul]
    exact hord k (n + 1) hk
  have hcoeff_pow_zero' : ∀ k, n < k → coeff n (g ^ k * derivative g) = 0 := by
    intro k hk
    rw [coeff_mul]
    apply Finset.sum_eq_zero
    intro ab hab
    have hsum := Finset.HasAntidiagonal.mem_antidiagonal.mp hab
    have hord : ∀ m j, j < m → coeff j (g ^ m) = 0 := by
      intro m
      induction m with
      | zero => intro j hj; omega
      | succ m ih =>
        intro j hj
        rw [pow_succ, coeff_mul]
        apply Finset.sum_eq_zero
        intro cd hcd
        have hs := Finset.HasAntidiagonal.mem_antidiagonal.mp hcd
        by_cases hd : cd.2 = 0
        · rw [hd, coeff_zero_eq_constantCoeff_apply, hg, mul_zero]
        · rw [ih cd.1 (by omega), zero_mul]
    rw [hord k ab.1 (by omega), zero_mul]
  rw [coeff_derivative, coeff_subst' hsub,
    finsum_eq_sum_of_support_subset _ (s := Finset.range (n + 2))]
  · rw [Finset.sum_mul, coeff_mul]
    have hrhs : coeff n ((derivative f).subst g * derivative g) =
        ∑ k ∈ Finset.range (n + 1),
          coeff k (derivative f) * coeff n (g ^ k * derivative g) := by
      rw [coeff_mul]
      have h1 : ∀ uv ∈ Finset.HasAntidiagonal.antidiagonal n,
          coeff uv.1 ((derivative f).subst g) * coeff uv.2 (derivative g) =
            ∑ k ∈ Finset.range (n + 1),
              coeff k (derivative f) * (coeff uv.1 (g ^ k) * coeff uv.2 (derivative g)) := by
        intro uv huv
        have hsum := Finset.HasAntidiagonal.mem_antidiagonal.mp huv
        rw [coeff_subst' hsub, finsum_eq_sum_of_support_subset _ (s := Finset.range (n + 1)),
          Finset.sum_mul]
        · apply Finset.sum_congr rfl
          intro k _; simp [smul_eq_mul, mul_assoc]
        · intro k hk
          by_contra hlt
          have hgt : n < k := by simpa using hlt
          apply hk
          dsimp only
          have hord : ∀ m j, j < m → coeff j (g ^ m) = 0 := by
            intro m
            induction m with
            | zero => intro j hj; omega
            | succ m ih =>
              intro j hj
              rw [pow_succ, coeff_mul]
              apply Finset.sum_eq_zero
              intro cd hcd
              have hs := Finset.HasAntidiagonal.mem_antidiagonal.mp hcd
              by_cases hd : cd.2 = 0
              · rw [hd, coeff_zero_eq_constantCoeff_apply, hg, mul_zero]
              · rw [ih cd.1 (by omega), zero_mul]
          rw [hord k uv.1 (by omega), smul_zero]
      rw [Finset.sum_congr rfl h1, Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro k _
      rw [← Finset.mul_sum, coeff_mul]
    rw [← coeff_mul, hrhs, Finset.sum_range_succ']
    simp only [pow_zero, coeff_one, Nat.succ_ne_zero, ↓reduceIte, smul_zero, zero_mul, add_zero]
    apply Finset.sum_congr rfl
    intro k _
    rw [smul_eq_mul, coeff_derivative]
    have hdpow : coeff (n + 1) (g ^ (k + 1)) * ((n : ℚ) + 1) =
        ((k + 1 : ℕ) : ℚ) * coeff n (g ^ k * derivative g) := by
      have hd := congrArg (coeff n) (derivative_pow g (k + 1))
      rw [coeff_derivative, Nat.add_sub_cancel, mul_assoc, ← nsmul_eq_mul, map_nsmul,
        nsmul_eq_mul] at hd
      exact hd
    push_cast at hdpow ⊢
    linear_combination (coeff (k + 1) f) * hdpow
  · intro k hk
    by_contra hlt
    have hgt : n + 1 < k := by
      rw [Finset.mem_coe, Finset.mem_range] at hlt
      omega
    apply hk
    dsimp only
    rw [hcoeff_pow_zero k hgt, smul_zero]

private theorem expSeries_subst_logSeries : expSeries.subst logSeries = 1 + PowerSeries.X := by
  let g := expSeries.subst logSeries - (1 + PowerSeries.X)
  have hde : (1 + PowerSeries.X) * derivative g = g := by
    have h1 : derivative (expSeries.subst logSeries) =
        expSeries.subst logSeries * derivative logSeries := by
      rw [derivative_subst_aux _ _ constantCoeff_logSeries, derivative_expSeries]
    have h2 : (1 + PowerSeries.X) * derivative (expSeries.subst logSeries) =
        expSeries.subst logSeries := by
      rw [h1, mul_left_comm, one_add_X_mul_derivative_logSeries, mul_one]
    have h3 : derivative (1 + PowerSeries.X : PowerSeries ℚ) = 1 := by simp
    dsimp only [g]
    rw [map_sub, mul_sub, h2, h3, mul_one]
  have h0 : coeff 0 g = 0 := by
    dsimp only [g]
    have hcs : constantCoeff (expSeries.subst logSeries) = constantCoeff expSeries :=
      PowerSeries.constantCoeff_subst_of_constantCoeff_zero constantCoeff_logSeries expSeries
    rw [map_sub, coeff_zero_eq_constantCoeff_apply, hcs, constantCoeff_expSeries]
    simp
  have hall : ∀ k, coeff k g = 0 := by
    intro k
    induction k with
    | zero => exact h0
    | succ k ih =>
      have hk := congrArg (coeff k) hde
      rw [add_mul, one_mul, map_add, coeff_derivative] at hk
      cases k with
      | zero =>
        rw [coeff_zero_X_mul, add_zero, ih] at hk
        simpa using hk
      | succ k =>
        rw [coeff_succ_X_mul, coeff_derivative, ih] at hk
        have hpos : ((k + 2 : ℕ) : ℚ) ≠ 0 := by positivity
        have : coeff (k + 2) g * ((k + 2 : ℕ) : ℚ) = 0 := by
          push_cast at hk ⊢; linarith
        exact (mul_eq_zero.mp this).resolve_right hpos
  exact sub_eq_zero.mp (PowerSeries.ext hall)

private theorem logSeries_subst_expSeries_sub_one :
    logSeries.subst (expSeries - 1) = PowerSeries.X := by
  have hc0 : constantCoeff (expSeries - 1) = 0 := by
    rw [map_sub, constantCoeff_expSeries, map_one, sub_self]
  have hde : expSeries * derivative (logSeries.subst (expSeries - 1)) = expSeries := by
    have hsub : HasSubst (expSeries - 1) := HasSubst.of_constantCoeff_zero' hc0
    rw [derivative_subst_aux _ _ hc0, show derivative (expSeries - 1) = expSeries by
      simp [derivative_expSeries]]
    have h1 := congrArg (PowerSeries.substAlgHom hsub) one_add_X_mul_derivative_logSeries
    rw [map_mul, map_add, map_one, coe_substAlgHom hsub, subst_X hsub, add_sub_cancel] at h1
    rw [← mul_assoc, h1, one_mul]
  have hunit : IsUnit expSeries := by
    rw [PowerSeries.isUnit_iff_constantCoeff, constantCoeff_expSeries]
    exact isUnit_one
  have hderiv : derivative (logSeries.subst (expSeries - 1)) = 1 :=
    hunit.mul_left_cancel (hde.trans (mul_one expSeries).symm)
  apply derivative.ext
  · rw [hderiv]; simp
  · have hcs : constantCoeff (logSeries.subst (expSeries - 1)) = constantCoeff logSeries :=
      PowerSeries.constantCoeff_subst_of_constantCoeff_zero hc0 logSeries
    rw [hcs, constantCoeff_logSeries]
    simp

/-- Evaluating a formal power series at a nilpotent matrix (`A^n = 0`) is a `ℚ`-algebra
homomorphism `PowerSeries ℚ →ₐ[ℚ] Matrix (Fin n) (Fin n) ℚ`. -/
private def evalNilpotent {n : ℕ} (A : Matrix (Fin n) (Fin n) ℚ) (hA : A ^ n = 0) :
    PowerSeries ℚ →ₐ[ℚ] Matrix (Fin n) (Fin n) ℚ where
  toFun f := ∑ k ∈ Finset.range n, (coeff k f) • A ^ k
  map_one' := by
    cases n with
    | zero => exact Subsingleton.elim _ _
    | succ m =>
      rw [Finset.sum_eq_single 0]
      · simp
      · intro k _ hk; simp [coeff_one, hk]
      · simp
  map_mul' f g := by
    have hpow_zero : ∀ k, n ≤ k → A ^ k = 0 := by
      intro k hk
      obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hk
      rw [pow_add, hA, zero_mul]
    rw [Finset.sum_mul]
    simp_rw [Finset.mul_sum, smul_mul_smul_comm, ← pow_add]
    calc
      ∑ k ∈ Finset.range n, coeff k (f * g) • A ^ k
          = ∑ k ∈ Finset.range n,
              ∑ ab ∈ Finset.HasAntidiagonal.antidiagonal k, (coeff ab.1 f * coeff ab.2 g) • A ^ (ab.1 + ab.2) := by
            apply Finset.sum_congr rfl
            intro k _
            rw [coeff_mul, Finset.sum_smul]
            apply Finset.sum_congr rfl
            intro ab hab
            rw [Finset.HasAntidiagonal.mem_antidiagonal.mp hab]
      _ = ∑ ab ∈ (Finset.range n ×ˢ Finset.range n).filter (fun ab => ab.1 + ab.2 < n),
            (coeff ab.1 f * coeff ab.2 g) • A ^ (ab.1 + ab.2) := by
            rw [Finset.sum_sigma']
            refine Finset.sum_bij (fun x _ => x.2) ?_ ?_ ?_ ?_
            · rintro ⟨k, a, b⟩ hx
              simp only [Finset.mem_sigma, Finset.mem_range, Finset.HasAntidiagonal.mem_antidiagonal] at hx
              simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
              omega
            · rintro ⟨k1, a1, b1⟩ hx1 ⟨k2, a2, b2⟩ hx2 h
              simp only [Finset.mem_sigma, Finset.HasAntidiagonal.mem_antidiagonal] at hx1 hx2
              cases h
              congr 1; omega
            · rintro ⟨a, b⟩ hab
              simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hab
              exact ⟨⟨a + b, a, b⟩, by simp [hab.2], rfl⟩
            · intro _ _; rfl
      _ = ∑ ab ∈ Finset.range n ×ˢ Finset.range n,
            (coeff ab.1 f * coeff ab.2 g) • A ^ (ab.1 + ab.2) := by
            apply Finset.sum_subset (Finset.filter_subset _ _)
            intro ab hab hnot
            simp only [Finset.mem_filter, hab, true_and, not_lt] at hnot
            rw [hpow_zero _ hnot, smul_zero]
      _ = ∑ a ∈ Finset.range n, ∑ b ∈ Finset.range n,
            (coeff a f * coeff b g) • A ^ (a + b) := Finset.sum_product ..
  map_zero' := by simp
  map_add' f g := by simp [add_smul, Finset.sum_add_distrib]
  commutes' r := by
    cases n with
    | zero => exact Subsingleton.elim _ _
    | succ m =>
      rw [Finset.sum_eq_single 0]
      · simp [Algebra.algebraMap_eq_smul_one]
      · intro k _ hk; simp [coeff_C, hk]
      · simp

private theorem evalNilpotent_subst {n : ℕ} (A : Matrix (Fin n) (Fin n) ℚ) (hA : A ^ n = 0)
    (f g : PowerSeries ℚ) (hg : constantCoeff g = 0)
    (hB : (evalNilpotent A hA g) ^ n = 0) :
    evalNilpotent A hA (f.subst g) = evalNilpotent (evalNilpotent A hA g) hB f := by
  have hsub : HasSubst g := HasSubst.of_constantCoeff_zero' hg
  have hpow_zero : ∀ k, n ≤ k → A ^ k = 0 := by
    intro k hk
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hk
    rw [pow_add, hA, zero_mul]
  have hgpow : ∀ k j, j < k → coeff j (g ^ k) = 0 := by
    intro k
    induction k with
    | zero => intro j hj; omega
    | succ k ih =>
      intro j hj
      rw [pow_succ, coeff_mul]
      apply Finset.sum_eq_zero
      intro ab hab
      have hs := Finset.HasAntidiagonal.mem_antidiagonal.mp hab
      by_cases hb : ab.2 = 0
      · rw [hb, coeff_zero_eq_constantCoeff_apply, hg, mul_zero]
      · rw [ih ab.1 (by omega), zero_mul]
  change ∑ j ∈ Finset.range n, coeff j (f.subst g) • A ^ j =
    ∑ k ∈ Finset.range n, coeff k f • (evalNilpotent A hA g) ^ k
  have h1 : ∀ j ∈ Finset.range n,
      coeff j (f.subst g) • A ^ j =
        ∑ k ∈ Finset.range n, coeff k f • (coeff j (g ^ k) • A ^ j) := by
    intro j hj
    have hjn := Finset.mem_range.mp hj
    rw [coeff_subst' hsub, finsum_eq_sum_of_support_subset _ (s := Finset.range n),
      Finset.sum_smul]
    · apply Finset.sum_congr rfl
      intro k _; rw [smul_eq_mul, mul_smul]
    · intro k hk
      by_contra hlt
      have hge : n ≤ k := by simpa using hlt
      apply hk
      dsimp only
      rw [hgpow k j (by omega), smul_zero]
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  rw [← Finset.smul_sum, ← map_pow (evalNilpotent A hA) g k]
  rfl

private theorem strict_lower_pow_zero {n : ℕ} (N : Matrix (Fin n) (Fin n) ℚ)
    (hN : ∀ i j : Fin n, i.val ≤ j.val → N i j = 0) : N ^ n = 0 :=
  Matrix.ext fun i j => matrix_pow_entry_zero_of_rank N Fin.val hN n i j (by have := i.isLt; omega)

private theorem strict_lower_eval_strict {n : ℕ} (N : Matrix (Fin n) (Fin n) ℚ)
    (hN : ∀ i j : Fin n, i.val ≤ j.val → N i j = 0) (f : PowerSeries ℚ)
    (hf : constantCoeff f = 0) :
    ∀ i j : Fin n, i.val ≤ j.val →
      evalNilpotent N (strict_lower_pow_zero N hN) f i j = 0 := by
  intro i j hij
  change (∑ k ∈ Finset.range n, coeff k f • N ^ k) i j = 0
  rw [Matrix.sum_apply]
  apply Finset.sum_eq_zero
  intro k _
  cases k with
  | zero =>
    rw [coeff_zero_eq_constantCoeff_apply, hf, zero_smul, Matrix.zero_apply]
  | succ k =>
    rw [Matrix.smul_apply, smul_eq_mul,
      matrix_pow_entry_zero_of_rank N Fin.val hN (k + 1) i j (by omega), mul_zero]

private theorem evalNilpotent_congr {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℚ}
    (hA : A ^ n = 0) (hB : B ^ n = 0) (h : A = B) :
    evalNilpotent A hA = evalNilpotent B hB := by
  subst h; rfl

private theorem matLog_eq_evalNilpotent {n : ℕ} (U : Matrix (Fin n) (Fin n) ℚ)
    (hN : (U - 1) ^ n = 0) :
    matLog U = evalNilpotent (U - 1) hN logSeries := by
  unfold matLog
  change _ = ∑ k ∈ Finset.range n, coeff k logSeries • (U - 1) ^ k
  cases n with
  | zero => simp
  | succ m =>
    rw [Finset.sum_range_succ']
    simp only [logSeries, coeff_mk, ↓reduceIte, zero_smul, add_zero]
    rw [Finset.sum_Ico_eq_sum_range]
    apply Finset.sum_congr rfl
    intro k _
    simp [Nat.add_comm 1 k]

private theorem exp_eq_evalNilpotent {n : ℕ} (L : Matrix (Fin n) (Fin n) ℚ)
    (hL : L ^ n = 0) :
    IsNilpotent.exp L = evalNilpotent L hL expSeries := by
  rw [IsNilpotent.exp_eq_sum hL]
  change ∑ i ∈ Finset.range n, ((i.factorial : ℚ)⁻¹) • L ^ i =
    ∑ k ∈ Finset.range n, coeff k expSeries • L ^ k
  simp [expSeries]

theorem exp_matLog_of_strict {n : ℕ} (U : Matrix (Fin n) (Fin n) ℚ)
    (hU : ∀ i j : Fin n, i.val ≤ j.val → (U - 1) i j = 0) :
    IsNilpotent.exp (matLog U) = U := by
  have hN : (U - 1) ^ n = 0 := strict_lower_pow_zero (U - 1) hU
  have hLstrict : ∀ i j : Fin n, i.val ≤ j.val → matLog U i j = 0 := by
    rw [matLog_eq_evalNilpotent U hN]
    exact strict_lower_eval_strict (U - 1) hU logSeries constantCoeff_logSeries
  have hL : (matLog U) ^ n = 0 := strict_lower_pow_zero _ hLstrict
  rw [exp_eq_evalNilpotent _ hL]
  have hB : (evalNilpotent (U - 1) hN logSeries) ^ n = 0 := by
    rwa [← matLog_eq_evalNilpotent U hN]
  have heval := evalNilpotent_subst (U - 1) hN expSeries logSeries constantCoeff_logSeries hB
  rw [evalNilpotent_congr hL hB (matLog_eq_evalNilpotent U hN), ← heval,
    expSeries_subst_logSeries, map_add, map_one]
  have hX : evalNilpotent (U - 1) hN PowerSeries.X = U - 1 := by
    cases n with
    | zero => exact Subsingleton.elim _ _
    | succ m =>
      cases m with
      | zero =>
        ext i j
        simp [evalNilpotent, hU i j (by omega)]
      | succ m =>
        change ∑ k ∈ Finset.range (m + 2), coeff k PowerSeries.X • (U - 1) ^ k = U - 1
        rw [Finset.sum_eq_single 1]
        · simp
        · intro k _ hk; simp [coeff_X, hk]
        · simp
  rw [hX, add_sub_cancel]

theorem matLog_exp_of_strict {n : ℕ} (L : Matrix (Fin n) (Fin n) ℚ)
    (hL : ∀ i j : Fin n, i.val ≤ j.val → L i j = 0) :
    matLog (IsNilpotent.exp L) = L := by
  have hLn : L ^ n = 0 := strict_lower_pow_zero L hL
  have hexp_sub : IsNilpotent.exp L - 1 = evalNilpotent L hLn (expSeries - 1) := by
    rw [exp_eq_evalNilpotent L hLn, map_sub, map_one]
  have hc0 : constantCoeff (expSeries - 1) = 0 := by
    rw [map_sub, constantCoeff_expSeries, map_one, sub_self]
  have hNstrict : ∀ i j : Fin n, i.val ≤ j.val → (IsNilpotent.exp L - 1) i j = 0 := by
    rw [hexp_sub]
    exact strict_lower_eval_strict L hL (expSeries - 1) hc0
  have hNn : (IsNilpotent.exp L - 1) ^ n = 0 := strict_lower_pow_zero _ hNstrict
  rw [matLog_eq_evalNilpotent _ hNn]
  have hB : (evalNilpotent L hLn (expSeries - 1)) ^ n = 0 := by rwa [← hexp_sub]
  have heval := evalNilpotent_subst L hLn logSeries (expSeries - 1) hc0 hB
  rw [evalNilpotent_congr hNn hB hexp_sub, ← heval, logSeries_subst_expSeries_sub_one]
  cases n with
  | zero => exact Subsingleton.elim _ _
  | succ m =>
    cases m with
    | zero =>
      ext i j
      simp [evalNilpotent, hL i j (by omega)]
    | succ m =>
      change ∑ k ∈ Finset.range (m + 2), coeff k PowerSeries.X • L ^ k = L
      rw [Finset.sum_eq_single 1]
      · simp
      · intro k _ hk; simp [coeff_X, hk]
      · simp

theorem matLog_pow_of_strict {n : ℕ} (U : Matrix (Fin n) (Fin n) ℚ)
    (hU : ∀ i j : Fin n, i.val ≤ j.val → (U - 1) i j = 0) (N : ℕ) :
    matLog (U ^ N) = (N : ℚ) • matLog U := by
  have hN : (U - 1) ^ n = 0 := strict_lower_pow_zero (U - 1) hU
  have hLstrict : ∀ i j : Fin n, i.val ≤ j.val → matLog U i j = 0 := by
    rw [matLog_eq_evalNilpotent U hN]
    exact strict_lower_eval_strict (U - 1) hU logSeries constantCoeff_logSeries
  have hLnil : IsNilpotent (matLog U) := ⟨n, strict_lower_pow_zero _ hLstrict⟩
  have hpow : U ^ N = IsNilpotent.exp ((N : ℚ) • matLog U) := by
    conv_lhs => rw [← exp_matLog_of_strict U hU]
    rw [← jet_exp_nsmul _ hLnil N, Nat.cast_smul_eq_nsmul]
  rw [hpow, matLog_exp_of_strict]
  intro i j hij
  rw [Matrix.smul_apply, hLstrict i j hij, smul_zero]

/-- Legendre valuation bound: `ν_p(k!) ≤ k - 1` for every prime `p` and `k ≥ 1`. -/
theorem padicValNat_factorial_le_pred {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k) :
    padicValNat p k.factorial ≤ k - 1 := by
  let _ : Fact p.Prime := ⟨hp⟩
  have hleg := sub_one_mul_padicValNat_factorial (p := p) k
  have hdig_pos : 1 ≤ (Nat.digits p k).sum := by
    have hne : Nat.digits p k ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr (by omega)
    have hlast_ne : (Nat.digits p k).getLast hne ≠ 0 :=
      Nat.getLast_digit_ne_zero p (by omega)
    have hmem : (Nat.digits p k).getLast hne ∈ Nat.digits p k := List.getLast_mem hne
    have hle : (Nat.digits p k).getLast hne ≤ (Nat.digits p k).sum := List.le_sum_of_mem hmem
    omega
  have hp1 : 1 ≤ p - 1 := by have := hp.two_le; omega
  have hmul : padicValNat p k.factorial ≤ (p - 1) * padicValNat p k.factorial :=
    Nat.le_mul_of_pos_left _ hp1
  omega

/-- Elementary valuation bound: `ν_p(k) ≤ k - 1` for every prime `p` and `k ≥ 1`. -/
theorem padicValNat_le_pred {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k) :
    padicValNat p k ≤ k - 1 := by
  let _ : Fact p.Prime := ⟨hp⟩
  have hdvd : p ^ padicValNat p k ∣ k := pow_padicValNat_dvd
  have hle : p ^ padicValNat p k ≤ k := Nat.le_of_dvd (by omega) hdvd
  have h2 : ∀ t : ℕ, t < 2 ^ t := fun t => Nat.lt_two_pow_self
  have hpow : 2 ^ padicValNat p k ≤ p ^ padicValNat p k :=
    Nat.pow_le_pow_left hp.two_le _
  have := h2 (padicValNat p k)
  omega

/-- For every prime `p` and `k ≥ 1`, `p^(k-1) / k!` is `p`-integral (so `p^k / k! ∈ p R`). -/
theorem isPIntegral_pow_pred_div_factorial {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k) :
    IsPIntegral p ((p : ℚ) ^ (k - 1) / (k.factorial : ℚ)) := by
  let _ : Fact p.Prime := ⟨hp⟩
  have hv : k.factorial.factorization p ≤ k - 1 := by
    rw [Nat.factorization_def _ hp]
    exact padicValNat_factorial_le_pred hp hk
  have hfac : p ^ k.factorial.factorization p * ordCompl[p] k.factorial = k.factorial :=
    Nat.ordProj_mul_ordCompl_eq_self k.factorial p
  have hcop : p.Coprime (ordCompl[p] k.factorial) :=
    Nat.coprime_ordCompl hp (Nat.factorial_ne_zero k)
  refine (isPIntegral_iff_coprime_mul_int hp _).mpr
    ⟨ordCompl[p] k.factorial, ((p ^ (k - 1 - k.factorial.factorization p) : ℕ) : ℤ), hcop, ?_⟩
  have hfac_q : (p : ℚ) ^ k.factorial.factorization p * ((ordCompl[p] k.factorial : ℕ) : ℚ) =
      (k.factorial : ℚ) := by exact_mod_cast hfac
  have hpow : (p : ℚ) ^ (k - 1) =
      (p : ℚ) ^ k.factorial.factorization p * (p : ℚ) ^ (k - 1 - k.factorial.factorization p) := by
    rw [← pow_add, Nat.add_sub_cancel' hv]
  have hne : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  rw [Int.cast_natCast, Nat.cast_pow]
  field_simp [hne]
  rw [hpow, ← hfac_q]
  ring

/-- For every prime `p` and `k ≥ 1`, `p^(k-1) / k` is `p`-integral (so `p^k / k ∈ p R`). -/
theorem isPIntegral_pow_pred_div {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k) :
    IsPIntegral p ((p : ℚ) ^ (k - 1) / (k : ℚ)) := by
  let _ : Fact p.Prime := ⟨hp⟩
  have hv : k.factorization p ≤ k - 1 := by
    rw [Nat.factorization_def _ hp]
    exact padicValNat_le_pred hp hk
  have hfac : p ^ k.factorization p * ordCompl[p] k = k := Nat.ordProj_mul_ordCompl_eq_self k p
  have hcop : p.Coprime (ordCompl[p] k) := Nat.coprime_ordCompl hp (by omega)
  refine (isPIntegral_iff_coprime_mul_int hp _).mpr
    ⟨ordCompl[p] k, ((p ^ (k - 1 - k.factorization p) : ℕ) : ℤ), hcop, ?_⟩
  have hfac_q : (p : ℚ) ^ k.factorization p * ((ordCompl[p] k : ℕ) : ℚ) = (k : ℚ) := by
    exact_mod_cast hfac
  have hpow : (p : ℚ) ^ (k - 1) =
      (p : ℚ) ^ k.factorization p * (p : ℚ) ^ (k - 1 - k.factorization p) := by
    rw [← pow_add, Nat.add_sub_cancel' hv]
  have hne : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [Int.cast_natCast, Nat.cast_pow]
  field_simp [hne]
  rw [hpow, ← hfac_q]
  ring

/-- **Lemma 14 (C0, Exp/log criterion).**
Let `p` be prime, `n ≥ 1`, `U ∈ M_n(ℤ)` lower unitriangular, `L = matLog (U_ℚ)`, and `m ≥ 0`.
Then `U^(p^(m+1)) ≡ I_n (mod p)` if and only if `p^m L` is entrywise `p`-integral. -/
theorem exp_log_unitriangular_criterion (p n m : ℕ) (hp : p.Prime) (hn : 1 ≤ n)
    (U : Matrix (Fin n) (Fin n) ℤ)
    (hdiag : ∀ i : Fin n, U i i = 1)
    (hlower : ∀ i j : Fin n, i.val < j.val → U i j = 0) :
    (U ^ (p ^ (m + 1))).map (Int.cast : ℤ → ZMod p) = 1 ↔
      ∀ i j : Fin n,
        IsPIntegral p ((p : ℚ) ^ m * matLog (U.map (Int.castRingHom ℚ)) i j) := by
  let _ : Fact p.Prime := ⟨hp⟩
  let UQ := U.map (Int.castRingHom ℚ)
  let L := matLog UQ
  have hUstrict : ∀ i j : Fin n, i.val ≤ j.val → (UQ - 1) i j = 0 := by
    intro i j hij
    rcases hij.lt_or_eq with hlt | heq
    · have hne : i ≠ j := fun e => hlt.ne (congrArg Fin.val e)
      simp [UQ, Matrix.one_apply_ne hne, hlower i j hlt]
    · obtain rfl : i = j := Fin.ext heq
      simp [UQ, hdiag i]
  have hN : (UQ - 1) ^ n = 0 := strict_lower_pow_zero (UQ - 1) hUstrict
  have hLstrict : ∀ i j : Fin n, i.val ≤ j.val → L i j = 0 := by
    dsimp only [L]
    rw [matLog_eq_evalNilpotent UQ hN]
    exact strict_lower_eval_strict (UQ - 1) hUstrict logSeries constantCoeff_logSeries
  have hLn : L ^ n = 0 := strict_lower_pow_zero L hLstrict
  have hLnil : IsNilpotent L := ⟨n, hLn⟩
  have hU_pow_strict : ∀ N : ℕ, ∀ i j : Fin n, i.val ≤ j.val → (U ^ N - 1) i j = 0 := by
    intro N i j hij
    have hq : ((U ^ N - 1).map (Int.castRingHom ℚ)) i j = 0 := by
      have h1 : (U ^ N).map (Int.castRingHom ℚ) = IsNilpotent.exp ((N : ℚ) • L) := by
        rw [Matrix.map_pow]
        change UQ ^ N = IsNilpotent.exp ((N : ℚ) • L)
        rw [← exp_matLog_of_strict UQ hUstrict, ← jet_exp_nsmul L hLnil N,
          Nat.cast_smul_eq_nsmul]
      rw [Matrix.map_sub _ (map_sub _), Matrix.map_one _ (map_zero _) (map_one _), h1]
      have hL' : ∀ r c : Fin n, r.val ≤ c.val → ((N : ℚ) • L) r c = 0 := fun r c hrc => by
        rw [Matrix.smul_apply, hLstrict r c hrc, smul_zero]
      have hL'n : ((N : ℚ) • L) ^ n = 0 := strict_lower_pow_zero _ hL'
      rw [exp_eq_evalNilpotent _ hL'n, ← map_one (evalNilpotent _ hL'n), ← map_sub]
      exact strict_lower_eval_strict _ hL' (expSeries - 1)
        (by rw [map_sub, constantCoeff_expSeries, map_one, sub_self]) i j hij
    simp only [Matrix.map_apply, Int.coe_castRingHom] at hq
    exact_mod_cast hq
  constructor
  · -- (→): `U^(p^(m+1)) = 1 + p A`, so `p^(m+1) L = log(1 + p A) = p * (p-integral)`.
    intro hmod
    have hdvd : ∀ i j : Fin n, (p : ℤ) ∣ (U ^ (p ^ (m + 1)) - 1) i j := by
      intro i j
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      have h := congrArg (fun M : Matrix (Fin n) (Fin n) (ZMod p) => M i j) hmod
      simpa [Matrix.map_apply, Matrix.one_apply, sub_eq_zero] using h
    choose A hA using hdvd
    let AM : Matrix (Fin n) (Fin n) ℤ := Matrix.of A
    have hA_eq : (U ^ (p ^ (m + 1))).map (Int.castRingHom ℚ) - 1 =
        (p : ℚ) • AM.map (Int.castRingHom ℚ) := by
      ext i j
      simp only [Matrix.sub_apply, Matrix.map_apply, Matrix.one_apply, Matrix.smul_apply,
        smul_eq_mul, Int.coe_castRingHom, AM, Matrix.of_apply]
      have h1 := hA i j
      simp only [Matrix.sub_apply, Matrix.one_apply] at h1
      split_ifs at h1 ⊢ <;> exact_mod_cast h1
    have hlog := matLog_pow_of_strict UQ hUstrict (p ^ (m + 1))
    rw [← Matrix.map_pow] at hlog
    have hAQ_int : ∀ k i j, IsPIntegral p ((AM.map (Int.castRingHom ℚ) ^ k) i j) := by
      intro k i j
      rw [← Matrix.map_pow]
      exact isPIntegral_intCast p hp _
    intro i j
    have hij := congrArg (fun M : Matrix (Fin n) (Fin n) ℚ => M i j) hlog
    simp only [Matrix.smul_apply, smul_eq_mul, Nat.cast_pow] at hij
    have hpm1 : (p : ℚ) ^ (m + 1) = (p : ℚ) * (p : ℚ) ^ m := by rw [pow_succ']
    have hp_ne : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
    have hL_expr : (p : ℚ) ^ m * L i j =
        ∑ k ∈ Finset.Ico 1 n,
          ((-1 : ℚ) ^ (k - 1)) * ((p : ℚ) ^ (k - 1) / (k : ℚ)) *
            ((AM.map (Int.castRingHom ℚ) ^ k) i j) := by
      apply mul_left_cancel₀ hp_ne
      rw [← mul_assoc, ← hpm1, ← hij]
      unfold matLog
      rw [hA_eq, Matrix.sum_apply, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k hk
      have hk1 : 1 ≤ k := (Finset.mem_Ico.mp hk).1
      rw [smul_pow, Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul]
      have hpk : (p : ℚ) ^ k = (p : ℚ) * (p : ℚ) ^ (k - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel hk1, pow_succ']
      rw [hpk]
      ring
    rw [hL_expr]
    refine isPIntegral_sum hp _ _ fun k hk => ?_
    have hk1 : 1 ≤ k := (Finset.mem_Ico.mp hk).1
    exact isPIntegral_mul hp
      (isPIntegral_mul hp (isPIntegral_pow hp (isPIntegral_neg hp (isPIntegral_one p hp)) _)
        (isPIntegral_pow_pred_div hp hk1))
      (hAQ_int k i j)
  · -- (←): `p^m L ∈ M_n(R)` implies `U^(p^(m+1)) = exp(p • (p^m L)) ∈ I + p M_n(R)`.
    intro hLint
    let M : Matrix (Fin n) (Fin n) ℚ := (p : ℚ) ^ m • L
    have hM_int : ∀ i j, IsPIntegral p (M i j) := hLint
    have hMpow_int : ∀ k i j, IsPIntegral p ((M ^ k) i j) := by
      intro k
      induction k with
      | zero =>
        intro i j
        simp only [pow_zero, Matrix.one_apply]
        split_ifs
        · exact isPIntegral_one p hp
        · exact isPIntegral_zero p hp
      | succ k ih =>
        intro i j
        rw [pow_succ, Matrix.mul_apply]
        exact isPIntegral_sum hp _ _ fun r _ => isPIntegral_mul hp (ih i r) (hM_int r j)
    have hpow_exp : (U ^ (p ^ (m + 1))).map (Int.castRingHom ℚ) = IsNilpotent.exp ((p : ℚ) • M) := by
      rw [Matrix.map_pow]
      change UQ ^ (p ^ (m + 1)) = IsNilpotent.exp ((p : ℚ) • M)
      rw [← exp_matLog_of_strict UQ hUstrict, ← jet_exp_nsmul L hLnil (p ^ (m + 1))]
      congr 1
      dsimp only [M]
      rw [← Nat.cast_smul_eq_nsmul ℚ, smul_smul, Nat.cast_pow, pow_succ']
    have hpM_nil : ((p : ℚ) • M) ^ n = 0 := by
      dsimp only [M]
      rw [smul_smul, smul_pow, hLn, smul_zero]
    ext i j
    rw [Matrix.map_apply]
    have hdiff_div : IsPIntegral p ((((U ^ (p ^ (m + 1))) i j -
        (1 : Matrix (Fin n) (Fin n) ℤ) i j : ℤ) : ℚ) / (p : ℚ)) := by
      have hexp := congrArg (fun X : Matrix (Fin n) (Fin n) ℚ => X i j) hpow_exp
      rw [IsNilpotent.exp_eq_sum hpM_nil, Matrix.sum_apply] at hexp
      cases n with
      | zero => omega
      | succ n' =>
        rw [Finset.sum_range_succ'] at hexp
        simp only [Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero, one_smul] at hexp
        have hsub_eq : ((((U ^ (p ^ (m + 1))) i j -
            (1 : Matrix (Fin n'.succ) (Fin n'.succ) ℤ) i j : ℤ) : ℚ)) / (p : ℚ) =
            ∑ k ∈ Finset.range n',
              ((p : ℚ) ^ k / ((k + 1).factorial : ℚ)) * ((M ^ (k + 1)) i j) := by
          have hp_ne : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
          have h1 : (((U ^ (p ^ (m + 1))) i j : ℤ) : ℚ) -
              ((1 : Matrix (Fin n'.succ) (Fin n'.succ) ℚ) i j) =
              ∑ k ∈ Finset.range n',
                (((k + 1).factorial : ℚ)⁻¹) * ((((p : ℚ) • M) ^ (k + 1)) i j) := by
            have := hexp
            simp only [Matrix.map_apply, Int.coe_castRingHom, Matrix.smul_apply,
              smul_eq_mul] at this
            linarith
          have hcast : (((U ^ (p ^ (m + 1))) i j -
              (1 : Matrix (Fin n'.succ) (Fin n'.succ) ℤ) i j : ℤ) : ℚ) =
              (((U ^ (p ^ (m + 1))) i j : ℤ) : ℚ) -
              ((1 : Matrix (Fin n'.succ) (Fin n'.succ) ℚ) i j) := by
            simp [Matrix.one_apply]
          rw [hcast, h1, div_eq_mul_inv, Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro k _
          rw [smul_pow, Matrix.smul_apply, smul_eq_mul, pow_succ']
          field_simp [hp_ne]
        rw [hsub_eq]
        refine isPIntegral_sum hp _ _ fun k _ => ?_
        exact isPIntegral_mul hp
          (by simpa [Nat.succ_eq_add_one] using
            isPIntegral_pow_pred_div_factorial hp (Nat.succ_pos k))
          (hMpow_int (k + 1) i j)
    have hpmod0 := (pMod_eq_zero_iff_div_pIntegral hp (isPIntegral_intCast p hp _)).mpr hdiff_div
    rw [pMod_intCast] at hpmod0
    have heq : (((U ^ (p ^ (m + 1))) i j : ℤ) : ZMod p) -
        (((1 : Matrix (Fin n) (Fin n) ℤ) i j : ℤ) : ZMod p) = 0 := by
      simpa using hpmod0
    rw [sub_eq_zero] at heq
    rw [heq]
    simp [Matrix.one_apply]

end EveryIntegerSubstitutionMatrixHasPThPower
