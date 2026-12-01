/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib
public import EveryIntegerSubstitutionMatrixHasPThPower.JuliaSeries
public import EveryIntegerSubstitutionMatrixHasPThPower.LinearRange
public import EveryIntegerSubstitutionMatrixHasPThPower.BellBoundary

set_option autoImplicit false

/-!
# `p`-adic behaviour of the Julia coefficients (claim C4)

Write `d = e + 2` for the cutoff size and `L = log J_{d+1}`, the jet derivation matrix of
the Julia series. Given `J_d ^ p ≡ I` and the shape `J_{d+1} ^ p ≡ I + c E_{d,1}` (claims C1
and C2), the exp/log criterion gives `v_m ∈ ℤ_(p)` for `m < d` and `p v_d ∈ ℤ_(p)`. Every
entry of `L` other than `(d, 1)` reads only coefficients below `d`, so for `k ≥ 2` the corner
of `L^k` is `p`-integral, and the corner of `J^p = exp (p L)` is `p v_d` modulo `p ℤ_(p)`.
-/

@[expose] public noncomputable section

namespace EveryIntegerSubstitutionMatrixHasPThPower

namespace JuliaPadic

open Matrix IsNilpotent JuliaSeries

variable {p : ℕ}

theorem isPIntegral_zero (hp : p.Prime) : IsPIntegral p 0 := by
  simpa using PIntegral.intCast hp 0

theorem isPIntegral_one (hp : p.Prime) : IsPIntegral p 1 := by
  simpa using PIntegral.intCast hp 1

/-- An entry of the jet derivation matrix is `p`-integral when every coefficient it reads is. -/
theorem jet_entry_mem (hp : p.Prime) (w : ℕ → ℚ) {n : ℕ} (i j : Fin n)
    (h : ∀ k ≤ i.val, k + j.val = i.val + 1 → IsPIntegral p (w k)) :
    IsPIntegral p (jetDerivationMatrix w n i j) := by
  unfold jetDerivationMatrix
  rw [← PIntegral.mem_subring hp]
  apply Subring.sum_mem
  intro ab hab
  have e := Finset.HasAntidiagonal.mem_antidiagonal.mp hab
  split_ifs with hj
  · exact PIntegral.mul hp (PIntegral.natCast hp _) (h ab.1 (by omega) (by omega))
  · exact isPIntegral_zero hp

/-- Powers of a strictly lower triangular matrix keep `p`-integral rows below `d`. -/
theorem pow_entry_mem (hp : p.Prime) {n : ℕ} (L : Matrix (Fin n) (Fin n) ℚ) (d : ℕ)
    (strict : ∀ i j : Fin n, i.val ≤ j.val → L i j = 0)
    (rows : ∀ i j : Fin n, i.val < d → IsPIntegral p (L i j)) (k : ℕ) :
    ∀ i j : Fin n, i.val < d → IsPIntegral p ((L ^ k) i j) := by
  induction k with
  | zero =>
    intro i j _
    rw [pow_zero, Matrix.one_apply]
    split_ifs
    · exact isPIntegral_one hp
    · exact isPIntegral_zero hp
  | succ k ih =>
    intro i j hi
    rw [pow_succ', Matrix.mul_apply, ← PIntegral.mem_subring hp]
    apply Subring.sum_mem
    intro t _
    by_cases ht : i.val ≤ t.val
    · rw [strict i t ht, zero_mul]
      exact isPIntegral_zero hp
    · exact PIntegral.mul hp (rows i t hi) (ih t j (by omega))

/-- For `k ≥ 2` the corner `(L^k)(d, 1)` is `p`-integral when every other entry of `L` is. -/
theorem corner_pow_mem (hp : p.Prime) (e : ℕ) (L : Matrix (Fin (e + 2 + 1)) (Fin (e + 2 + 1)) ℚ)
    (strict : ∀ i j : Fin (e + 2 + 1), i.val ≤ j.val → L i j = 0)
    (off : ∀ i j : Fin (e + 2 + 1), ¬ (i.val = e + 2 ∧ j.val = 1) → IsPIntegral p (L i j))
    (k : ℕ) :
    IsPIntegral p ((L ^ (k + 1 + 1)) (Fin.last (e + 2)) ⟨1, by omega⟩) := by
  rw [pow_succ', Matrix.mul_apply, ← PIntegral.mem_subring hp]
  apply Subring.sum_mem
  intro t _
  by_cases ht : t.val ≤ 1
  · rw [matrix_pow_entry_zero_of_rank _ Fin.val strict (k + 1) t
      (⟨1, by omega⟩ : Fin (e + 2 + 1)) (by show t.val < 1 + (k + 1); omega), mul_zero]
    exact isPIntegral_zero hp
  · by_cases htd : e + 2 ≤ t.val
    · rw [strict (Fin.last (e + 2)) t (by show e + 2 ≤ t.val; exact htd), zero_mul]
      exact isPIntegral_zero hp
    · exact PIntegral.mul hp (off _ t (by rintro ⟨-, h⟩; omega))
        (pow_entry_mem hp L (e + 2) strict (fun i j hi => off i j (by rintro ⟨h, -⟩; omega))
          (k + 1) t _ (by omega))

/-- The corner of `exp (p L)` is `p L(d, 1)` modulo `p ℤ_(p)`. -/
theorem exp_corner (hp : p.Prime) (e : ℕ) (L : Matrix (Fin (e + 2 + 1)) (Fin (e + 2 + 1)) ℚ)
    (strict : ∀ i j : Fin (e + 2 + 1), i.val ≤ j.val → L i j = 0)
    (off : ∀ i j : Fin (e + 2 + 1), ¬ (i.val = e + 2 ∧ j.val = 1) → IsPIntegral p (L i j)) :
    IsPIntegral p (((p : ℚ) * L (Fin.last (e + 2)) ⟨1, by omega⟩ -
      exp ((p : ℚ) • L) (Fin.last (e + 2)) ⟨1, by omega⟩) / p) := by
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have nilL : L ^ (e + 2 + 1) = 0 := Matrix.ext fun i j =>
    matrix_pow_entry_zero_of_rank _ Fin.val strict _ i j (by have := i.isLt; omega)
  have nil : ((p : ℚ) • L) ^ (e + 2 + 1) = 0 := by rw [smul_pow, nilL, smul_zero]
  have hne : Fin.last (e + 2) ≠ ⟨1, by omega⟩ := fun h => by
    have := congrArg Fin.val h
    simp only [Fin.val_last] at this
    omega
  have term (k : ℕ) :
      (((k + 1 + 1).factorial : ℚ)⁻¹ • ((p : ℚ) • L) ^ (k + 1 + 1)) (Fin.last (e + 2))
          ⟨1, by omega⟩ =
        ((p : ℚ) ^ (k + 1 + 1) / ((k + 1 + 1).factorial : ℕ) / p) *
          (L ^ (k + 1 + 1)) (Fin.last (e + 2)) ⟨1, by omega⟩ * p := by
    have hf : ((k + 1 + 1).factorial : ℚ) ≠ 0 := by positivity
    rw [Matrix.smul_apply, smul_pow, Matrix.smul_apply, smul_eq_mul, smul_eq_mul]
    field_simp
  have split : exp ((p : ℚ) • L) (Fin.last (e + 2)) ⟨1, by omega⟩ =
      (∑ k ∈ Finset.range (e + 1), ((p : ℚ) ^ (k + 1 + 1) / ((k + 1 + 1).factorial : ℕ) / p) *
        (L ^ (k + 1 + 1)) (Fin.last (e + 2)) ⟨1, by omega⟩ * p) +
      (p : ℚ) * L (Fin.last (e + 2)) ⟨1, by omega⟩ := by
    rw [exp_eq_sum nil, Matrix.sum_apply, Finset.sum_range_succ', Finset.sum_range_succ']
    simp only [term, zero_add, Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, inv_one,
      pow_zero, pow_one, Matrix.one_apply_ne hne, Matrix.smul_apply, smul_eq_mul,
      mul_zero, one_mul, add_zero]
  have alg : ∀ A S : ℚ, ((p : ℚ) * A - (S * p + p * A)) / p = -S := fun A S => by
    rw [div_eq_iff hp0]
    ring
  rw [split, ← Finset.sum_mul, alg, ← PIntegral.mem_subring hp]
  apply Subring.neg_mem
  apply Subring.sum_mem
  intro k _
  exact PIntegral.mul hp (PIntegral.pow_div_factorial hp (by omega)) (corner_pow_mem hp e L strict off k)

/-- If `N * N = 0` then `(1 + N)^k = 1 + k • N`. -/
theorem one_add_pow_of_mul_self {R : Type*} [Ring R] (N : R) (h : N * N = 0) (k : ℕ) :
    (1 + N) ^ k = 1 + k • N := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [_root_.pow_succ, ih, mul_add, mul_one, add_mul, one_mul, smul_mul_assoc, h, smul_zero, add_zero,
      succ_nsmul]
    abel

/-- `p v_d` and `(p v_d - c) / p` from the C1 identity and the C2 shape. -/
theorem julia_padic (hp : p.Prime) (a : ℕ → ℤ) (v : PowerSeries ℚ)
    (hv : IsJuliaSeries (substSeries a) v) (e : ℕ)
    (hC1 : (substMatrix a (e + 2) ^ p).map (Int.cast : ℤ → ZMod p) = 1)
    (hC2 : ∀ i j : Fin (e + 2 + 1), ¬ (i = Fin.last (e + 2) ∧ (j : ℕ) = 1) →
      (substMatrix a (e + 2 + 1) ^ p).map (Int.cast : ℤ → ZMod p) i j =
        (1 : Matrix (Fin (e + 2 + 1)) (Fin (e + 2 + 1)) (ZMod p)) i j) :
    (∀ m, 2 ≤ m → m < e + 2 → IsPIntegral p (dividedCoeff v m)) ∧
      IsPIntegral p (p * dividedCoeff v (e + 2)) ∧
      IsPIntegral p ((p * dividedCoeff v (e + 2) -
        ((substMatrix a (e + 2 + 1) ^ p) (Fin.last (e + 2)) ⟨1, by omega⟩ : ℤ)) / p) := by
  obtain ⟨v₀, v₁, -⟩ := id hv
  have upper (n : ℕ) : ∀ i j : Fin n, i < j → substMatrix a n i j = 0 :=
    fun i j h => partialBell_zero_of_lt a i.val j.val h
  have diag (n : ℕ) : ∀ i : Fin n, substMatrix a n i i = 1 := fun i => partialBell_diag a i.val
  -- (a) from C1 and the criterion with `m = 0`.
  have partA : ∀ m, 2 ≤ m → m < e + 2 → IsPIntegral p (dividedCoeff v m) := by
    intro m _ hm
    have crit := MatrixLog.criterion p hp (e + 2) (substMatrix a (e + 2)) (upper _) (diag _) 0
    rw [zero_add, pow_one] at crit
    have h := (crit.mp hC1) ⟨m, hm⟩ ⟨1, by omega⟩
    rw [pow_zero, one_mul, julia_log_entry hv (n := e + 2) (by omega)] at h
    exact h
  have coeffMem : ∀ k, k < e + 2 → IsPIntegral p (dividedCoeff v k) := by
    intro k hk
    by_cases hk2 : 2 ≤ k
    · exact partA k hk2 hk
    · rcases (show k = 0 ∨ k = 1 by omega) with h | h
      · rw [h, dividedCoeff_zero v₀]; exact isPIntegral_zero hp
      · rw [h, dividedCoeff_one v₁]; exact isPIntegral_zero hp
  -- `J_{d+1} ^ (p^2) ≡ I` from the C2 shape.
  have hsq : (substMatrix a (e + 2 + 1) ^ p ^ (1 + 1)).map (Int.cast : ℤ → ZMod p) = 1 := by
    obtain ⟨N, hNdef⟩ : ∃ N : Matrix (Fin (e + 2 + 1)) (Fin (e + 2 + 1)) (ZMod p),
        N = (substMatrix a (e + 2 + 1) ^ p).map (Int.cast : ℤ → ZMod p) - 1 := ⟨_, rfl⟩
    have hM : (substMatrix a (e + 2 + 1) ^ p).map (Int.cast : ℤ → ZMod p) = 1 + N := by
      rw [hNdef, add_sub_cancel]
    have hN : ∀ i j : Fin (e + 2 + 1), ¬ (i = Fin.last (e + 2) ∧ (j : ℕ) = 1) → N i j = 0 := fun i j h => by
      rw [hNdef, Matrix.sub_apply, hC2 i j h, sub_self]
    have hNN : N * N = 0 := by
      ext i j
      rw [Matrix.mul_apply, Matrix.zero_apply]
      apply Finset.sum_eq_zero
      intro t _
      by_cases ht : i = Fin.last (e + 2) ∧ (t : ℕ) = 1
      · have ht' : ¬ (t = Fin.last (e + 2) ∧ (j : ℕ) = 1) := fun h => by
          have h3 := congrArg Fin.val h.1
          rw [Fin.val_last] at h3
          omega
        rw [hN t j ht', mul_zero]
      · rw [hN i t ht, zero_mul]
    have hpN : p • N = 0 := by
      ext i j
      rw [Matrix.smul_apply, nsmul_eq_mul, ZMod.natCast_self, zero_mul, Matrix.zero_apply]
    rw [show p ^ (1 + 1) = p * p by ring, pow_mul]
    change ((substMatrix a (e + 2 + 1) ^ p) ^ p).map (Int.castRingHom (ZMod p)) = 1
    rw [Matrix.map_pow]
    change ((substMatrix a (e + 2 + 1) ^ p).map (Int.cast : ℤ → ZMod p)) ^ p = 1
    rw [hM, one_add_pow_of_mul_self N hNN, hpN, add_zero]
  have crit1 := MatrixLog.criterion p hp (e + 2 + 1) (substMatrix a (e + 2 + 1)) (upper _)
    (diag _) 1
  have hlast := (crit1.mp hsq) (Fin.last (e + 2)) ⟨1, by omega⟩
  rw [pow_one, julia_log_entry hv (n := e + 2 + 1) (by omega), Fin.val_last] at hlast
  refine ⟨partA, hlast, ?_⟩
  -- The corner congruence.
  obtain ⟨L, hLdef⟩ : ∃ L : Matrix (Fin (e + 2 + 1)) (Fin (e + 2 + 1)) ℚ,
      L = jetDerivationMatrix (dividedCoeff v) (e + 2 + 1) := ⟨_, rfl⟩
  have strict : ∀ i j : Fin (e + 2 + 1), i.val ≤ j.val → L i j = 0 := fun i j h => by
    rw [hLdef]
    exact jetDerivationMatrix_strict _ (dividedCoeff_zero v₀) (dividedCoeff_one v₁) _ i j h
  have off : ∀ i j : Fin (e + 2 + 1), ¬ (i.val = e + 2 ∧ j.val = 1) → IsPIntegral p (L i j) := by
    intro i j hij
    rw [hLdef]
    apply jet_entry_mem hp
    intro k hk hkj
    apply coeffMem k
    have := i.isLt
    by_contra hk'
    exact hij ⟨by omega, by omega⟩
  have hcorner := exp_corner hp e L strict off
  have hnil : IsNilpotent L := ⟨e + 2 + 1, Matrix.ext fun i j =>
    matrix_pow_entry_zero_of_rank _ Fin.val strict _ i j (by have := i.isLt; omega)⟩
  have hexp : exp L = (substMatrix a (e + 2 + 1)).map (Int.castRingHom ℚ) := by
    rw [hLdef]
    exact julia_exp_eq hv (by omega)
  have hpow : exp ((p : ℚ) • L) = (substMatrix a (e + 2 + 1) ^ p).map (Int.castRingHom ℚ) := by
    have hs : (p : ℚ) • L = p • L := by
      ext i j
      simp [Matrix.smul_apply, nsmul_eq_mul]
    rw [hs, jet_exp_nsmul L hnil p, hexp, Matrix.map_pow]
  have hcol : L (Fin.last (e + 2)) ⟨1, by omega⟩ = dividedCoeff v (e + 2) := by
    rw [hLdef, jet_col_one, Fin.val_last]
  rw [hpow, hcol] at hcorner
  exact hcorner

/-- Integrality of `x` against divisibility of `c`, given `p x ∈ ℤ_(p)` and
`p x ≡ c (mod p)`; otherwise `ν_p(x) = -1`. -/
theorem integral_iff_dvd (hp : p.Prime) {x : ℚ} {c : ℤ} (h1 : IsPIntegral p (p * x))
    (h2 : IsPIntegral p ((p * x - c) / p)) :
    (IsPIntegral p x ↔ (p : ℤ) ∣ c) ∧ (¬ (p : ℤ) ∣ c → padicValRat p x = -1) := by
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have iff : IsPIntegral p x ↔ (p : ℤ) ∣ c := by
    constructor
    · intro hx
      apply PIntegral.int_dvd hp
      have e : (c : ℚ) / p = x + -((p * x - c) / p) := by
        field_simp
        ring
      rw [e]
      exact PIntegral.add hp hx (PIntegral.neg h2)
    · rintro ⟨t, ht⟩
      have e : x = (p * x - c) / p + (t : ℤ) := by
        rw [ht]
        push_cast
        field_simp
        ring
      rw [e]
      exact PIntegral.add hp h2 (PIntegral.intCast hp t)
  exact ⟨iff, fun hc => PIntegral.padicValRat_eq_neg_one hp h1 (fun hx => hc (iff.mp hx))⟩

/-- Under the off-corner shape, `J_{d+1}^p ≡ I` exactly when `p` divides the corner. -/
theorem identity_iff_corner_dvd (hp : p.Prime) (a : ℕ → ℤ) (e : ℕ)
    (hC2 : ∀ i j : Fin (e + 2 + 1), ¬ (i = Fin.last (e + 2) ∧ (j : ℕ) = 1) →
      (substMatrix a (e + 2 + 1) ^ p).map (Int.cast : ℤ → ZMod p) i j =
        (1 : Matrix (Fin (e + 2 + 1)) (Fin (e + 2 + 1)) (ZMod p)) i j) :
    (substMatrix a (e + 2 + 1) ^ p).map (Int.cast : ℤ → ZMod p) = 1 ↔
      (p : ℤ) ∣ (substMatrix a (e + 2 + 1) ^ p) (Fin.last (e + 2)) ⟨1, by omega⟩ := by
  have hne : Fin.last (e + 2) ≠ ⟨1, by omega⟩ := fun h => by
    have := congrArg Fin.val h
    simp only [Fin.val_last] at this
    omega
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  constructor
  · intro h
    have := congrFun (congrFun h (Fin.last (e + 2))) ⟨1, by omega⟩
    rw [Matrix.map_apply, Matrix.one_apply_ne hne] at this
    exact this
  · intro h
    ext i j
    by_cases hc : i = Fin.last (e + 2) ∧ (j : ℕ) = 1
    · obtain ⟨rfl, hj⟩ := hc
      have hj' : j = ⟨1, by omega⟩ := Fin.ext hj
      rw [hj', Matrix.map_apply, h, Matrix.one_apply_ne hne]
    · exact hC2 i j hc

end JuliaPadic

end EveryIntegerSubstitutionMatrixHasPThPower
