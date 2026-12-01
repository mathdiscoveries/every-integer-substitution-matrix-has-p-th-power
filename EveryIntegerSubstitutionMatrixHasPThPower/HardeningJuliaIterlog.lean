/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import EveryIntegerSubstitutionMatrixHasPThPower.Basic
public import EveryIntegerSubstitutionMatrixHasPThPower.HardeningExpLog
public import EveryIntegerSubstitutionMatrixHasPThPower.BellSeries
public import EveryIntegerSubstitutionMatrixHasPThPower.StirlingBell
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

set_option autoImplicit false

@[expose] public noncomputable section

namespace EveryIntegerSubstitutionMatrixHasPThPower

open PowerSeries

/-- The `m`-th divided-power coefficient `v_m` of the Julia series (iterative logarithm)
of `f(x) = x + ∑_{k ≥ 2} a_k x^k / k!`, defined for `m ≥ 2` as entry `(m, 1)` of
`log J_{m+1}(a)` and `0` for `m < 2`. -/
def juliaCoeff (a : ℕ → ℤ) (m : ℕ) : ℚ :=
  if h : 2 ≤ m then
    matLog ((substMatrix a (m + 1)).map (Int.castRingHom ℚ)) ⟨m, by omega⟩ ⟨1, by omega⟩
  else 0

theorem juliaCoeff_zero (a : ℕ → ℤ) : juliaCoeff a 0 = 0 := by simp [juliaCoeff]
theorem juliaCoeff_one (a : ℕ → ℤ) : juliaCoeff a 1 = 0 := by simp [juliaCoeff]

private theorem substMatrix_strict_sub_one (a : ℕ → ℤ) (n : ℕ) (i j : Fin n)
    (hij : i.val ≤ j.val) :
    ((substMatrix a n).map (Int.castRingHom ℚ) - 1) i j = 0 := by
  rcases hij.lt_or_eq with hlt | heq
  · have hne : i ≠ j := fun e => hlt.ne (congrArg Fin.val e)
    simp [Matrix.one_apply_ne hne, substMatrix, partialBell_zero_of_lt a _ _ hlt]
  · obtain rfl : i = j := Fin.ext heq
    simp [substMatrix, partialBell_diag]

/-- Principal-block compatibility of `matLog` for lower-triangular matrices. -/
private theorem matLog_substMatrix_principal (a : ℕ → ℤ) {m n : ℕ} (hmn : m ≤ n)
    (i j : Fin m) :
    matLog ((substMatrix a m).map (Int.castRingHom ℚ)) i j =
      matLog ((substMatrix a n).map (Int.castRingHom ℚ))
        (Fin.castLE hmn i) (Fin.castLE hmn j) := by
  let U_m := (substMatrix a m).map (Int.castRingHom ℚ)
  let U_n := (substMatrix a n).map (Int.castRingHom ℚ)
  have hlower : ∀ r c : Fin n, r.val < c.val → (U_n - 1) r c = 0 := fun r c hrc =>
    substMatrix_strict_sub_one a n r c hrc.le
  have hsub : U_m - 1 = (U_n - 1).submatrix (Fin.castLE hmn) (Fin.castLE hmn) := by
    ext r c
    simp only [U_m, U_n, Matrix.sub_apply, Matrix.map_apply, Matrix.submatrix_apply,
      substMatrix, Matrix.of_apply, Matrix.one_apply, Fin.ext_iff, Fin.val_castLE]
  have hpow : ∀ k : ℕ, ((U_m - 1) ^ k) i j =
      ((U_n - 1) ^ k) (Fin.castLE hmn i) (Fin.castLE hmn j) := by
    intro k
    have hp := StirlingSmall.principal_pow hmn (U_n - 1) hlower k
    rw [← hsub] at hp
    exact congrArg (fun M : Matrix (Fin m) (Fin m) ℚ => M i j) hp
  unfold matLog
  rw [Matrix.sum_apply, Matrix.sum_apply]
  have hsub_range : Finset.Ico 1 m ⊆ Finset.Ico 1 n := by
    intro k hk
    simp only [Finset.mem_Ico] at hk ⊢
    omega
  rw [Finset.sum_subset hsub_range]
  · apply Finset.sum_congr rfl
    intro k _
    simp only [Matrix.smul_apply, smul_eq_mul]
    rw [show (((substMatrix a m).map (Int.castRingHom ℚ) - 1) ^ k) i j =
        (((substMatrix a n).map (Int.castRingHom ℚ) - 1) ^ k) (Fin.castLE hmn i) (Fin.castLE hmn j)
        from hpow k]
  · intro k hk hnot
    simp only [Finset.mem_Ico] at hk hnot
    have hkm : m ≤ k := by omega
    simp only [Matrix.smul_apply, smul_eq_mul]
    have hzero := matrix_pow_entry_zero_of_rank (U_m - 1) Fin.val (substMatrix_strict_sub_one a m) k
      i j (by have := i.isLt; omega)
    dsimp only [U_m] at hzero
    rw [hzero, mul_zero]

/-- Rational column interpolation: for every `n ≥ 2` and every `a : ℕ → ℤ`, there is a
rational sequence `v` with `v 0 = v 1 = 0` whose jet exponential matches column 1 of `J_n(a)`. -/
private theorem rational_jet_interpolate (a : ℕ → ℤ) (n : ℕ) (hn : 2 ≤ n) :
    ∃ v : ℕ → ℚ, v 0 = 0 ∧ v 1 = 0 ∧
      ∀ i : Fin n, IsNilpotent.exp (jetDerivationMatrix v n) i ⟨1, by omega⟩ =
        (partialBell a i.val 1 : ℚ) := by
  have hone : 1 < n := by omega
  let colMatch (k : ℕ) (v : ℕ → ℚ) : Prop :=
    ∀ i : Fin n, i.val < k →
      IsNilpotent.exp (jetDerivationMatrix v n) i ⟨1, hone⟩ = (partialBell a i.val 1 : ℚ)
  have hinit : colMatch 2 (fun _ => 0) := by
    have hdz : jetDerivationMatrix (fun _ => (0 : ℚ)) n = 0 := by
      ext i j; simp [jetDerivationMatrix]
    intro i hi
    rw [hdz, IsNilpotent.exp_zero]
    by_cases heq : i = ⟨1, hone⟩
    · subst heq; simp [partialBell_diag]
    · have h0 : i.val = 0 := by
        have hne : i.val ≠ 1 := fun h => heq (Fin.ext h)
        omega
      rw [Matrix.one_apply_ne heq, h0]
      simp [partialBell]
  have hbuild : ∀ k : ℕ, ∃ v : ℕ → ℚ, v 0 = 0 ∧ v 1 = 0 ∧ colMatch (k + 2) v := by
    intro k
    induction k with
    | zero => exact ⟨fun _ => 0, rfl, rfl, hinit⟩
    | succ k ih =>
      obtain ⟨v, v₀, v₁, hprev⟩ := ih
      let m := k + 2
      by_cases hm : m < n
      · let row : Fin n := ⟨m, hm⟩
        let old := IsNilpotent.exp (jetDerivationMatrix v n) row ⟨1, hone⟩
        let w : ℕ → ℚ := fun t => if t = m then v t + (partialBell a m 1 : ℚ) - old else v t
        have w₀ : w 0 = 0 := by simp [w, m, v₀]
        have w₁ : w 1 = 0 := by simp [w, m, v₁]
        have hearlier : ∀ t < m, w t = v t := fun t ht => ite_eq_right ht.ne
        refine ⟨w, w₀, w₁, fun i hi => ?_⟩
        have hle : i.val ≤ m := by dsimp [m] at hi ⊢; omega
        have hdiff := jet_exponential_column_difference hone w v w₀ w₁ v₀ v₁ hearlier i hle
        rcases hle.lt_or_eq with hlt | heq
        · rw [hearlier _ hlt, sub_self, sub_eq_zero] at hdiff
          exact hdiff.trans (hprev i hlt)
        · have hirow : i = row := Fin.ext heq
          subst hirow
          change IsNilpotent.exp (jetDerivationMatrix w n) row ⟨1, hone⟩ - old = w m - v m at hdiff
          simp only [w, ↓reduceIte] at hdiff
          linarith
      · refine ⟨v, v₀, v₁, fun i _ => hprev i (by have := i.isLt; dsimp [m] at hm; omega)⟩
  obtain ⟨v, v₀, v₁, hmatch⟩ := hbuild n
  exact ⟨v, v₀, v₁, fun i => hmatch i (by have := i.isLt; omega)⟩

/-- For every `n ≥ 2`, `log J_n(a) = jetDerivationMatrix (juliaCoeff a) n`, and
`exp (jetDerivationMatrix (juliaCoeff a) n) = J_n(a)`. -/
theorem matLog_substMatrix_eq_jetDerivationMatrix (a : ℕ → ℤ) (n : ℕ) (hn : 2 ≤ n) :
    matLog ((substMatrix a n).map (Int.castRingHom ℚ)) =
      jetDerivationMatrix (juliaCoeff a) n ∧
    IsNilpotent.exp (jetDerivationMatrix (juliaCoeff a) n) =
      (substMatrix a n).map (Int.castRingHom ℚ) := by
  obtain ⟨v, v₀, v₁, hcol⟩ := rational_jet_interpolate a n hn
  have hexp : IsNilpotent.exp (jetDerivationMatrix v n) =
      (substMatrix a n).map (Int.castRingHom ℚ) :=
    jet_exponential_eq_of_column n (by omega) a v v₀ v₁ hcol
  have hlog : matLog ((substMatrix a n).map (Int.castRingHom ℚ)) = jetDerivationMatrix v n := by
    rw [← hexp, matLog_exp_of_strict _ (jetDerivationMatrix_strict v v₀ v₁ n)]
  have hcol_one : ∀ (u : ℕ → ℚ) (i : Fin n),
      jetDerivationMatrix u n i ⟨1, by omega⟩ = u i.val := by
    intro u i
    unfold jetDerivationMatrix
    rw [Finset.sum_eq_single (i.val, 0)]
    · simp
    · intro ab hab hne
      have hsum := Finset.HasAntidiagonal.mem_antidiagonal.mp hab
      have hnz : ab.2 ≠ 0 := fun e => hne (Prod.ext (by omega) e)
      simp [hnz]
    · simp
  have hagree : ∀ m < n, juliaCoeff a m = v m := by
    intro m hm
    by_cases hm2 : 2 ≤ m
    · simp only [juliaCoeff, hm2, ↓reduceDIte]
      rw [matLog_substMatrix_principal a (show m + 1 ≤ n by omega) ⟨m, by omega⟩ ⟨1, by omega⟩]
      change matLog ((substMatrix a n).map (Int.castRingHom ℚ)) ⟨m, hm⟩ ⟨1, by omega⟩ = v m
      rw [hlog, hcol_one v ⟨m, hm⟩]
    · rcases (by omega : m = 0 ∨ m = 1) with rfl | rfl
      · rw [juliaCoeff_zero, v₀]
      · rw [juliaCoeff_one, v₁]
  have hD_eq : jetDerivationMatrix (juliaCoeff a) n = jetDerivationMatrix v n := by
    ext i j
    unfold jetDerivationMatrix
    apply Finset.sum_congr rfl
    intro ab hab
    have hsum := Finset.HasAntidiagonal.mem_antidiagonal.mp hab
    have hlt : ab.1 < n := by have := i.isLt; omega
    split_ifs
    · rw [hagree ab.1 hlt]
    · rfl
  rw [hD_eq]
  exact ⟨hlog, hexp⟩

/-- Entrywise `p`-integrality of `p^r log J_n(a)` is equivalent to `p`-integrality of
`p^r v_2, …, p^r v_{n-1}`. -/
theorem isPIntegral_matLog_substMatrix_iff (p n r : ℕ) (hp : p.Prime) (hn : 2 ≤ n)
    (a : ℕ → ℤ) :
    (∀ i j : Fin n,
      IsPIntegral p ((p : ℚ) ^ r * matLog ((substMatrix a n).map (Int.castRingHom ℚ)) i j)) ↔
    (∀ m, 2 ≤ m → m < n → IsPIntegral p ((p : ℚ) ^ r * juliaCoeff a m)) := by
  have hlog := (matLog_substMatrix_eq_jetDerivationMatrix a n hn).1
  rw [hlog]
  constructor
  · intro hall m hm2 hmn
    have h1 := hall ⟨m, hmn⟩ ⟨1, by omega⟩
    have hcol : jetDerivationMatrix (juliaCoeff a) n ⟨m, hmn⟩ ⟨1, by omega⟩ = juliaCoeff a m := by
      unfold jetDerivationMatrix
      rw [Finset.sum_eq_single (m, 0)]
      · simp
      · intro ab hab hne
        have hsum : ab.1 + ab.2 = m := Finset.HasAntidiagonal.mem_antidiagonal.mp hab
        have hnz : ab.2 ≠ 0 := fun e => hne (Prod.ext (by omega) e)
        simp [hnz]
      · simp
    rwa [hcol] at h1
  · intro hv i j
    unfold jetDerivationMatrix
    rw [Finset.mul_sum]
    refine isPIntegral_sum hp _ _ fun ab hab => ?_
    have hsum := Finset.HasAntidiagonal.mem_antidiagonal.mp hab
    split_ifs
    · by_cases hab2 : 2 ≤ ab.1
      · have hlt : ab.1 < n := by have := i.isLt; omega
        rw [show (p : ℚ) ^ r * ((i.val.choose ab.1 : ℚ) * juliaCoeff a ab.1) =
            (i.val.choose ab.1 : ℚ) * ((p : ℚ) ^ r * juliaCoeff a ab.1) by ring]
        exact isPIntegral_mul hp (isPIntegral_natCast p hp _) (hv ab.1 hab2 hlt)
      · rcases (by omega : ab.1 = 0 ∨ ab.1 = 1) with h0 | h1
        · rw [h0, juliaCoeff_zero, mul_zero, mul_zero]; exact isPIntegral_zero p hp
        · rw [h1, juliaCoeff_one, mul_zero, mul_zero]; exact isPIntegral_zero p hp
    · rw [mul_zero]; exact isPIntegral_zero p hp

/-- **Corollary 15 (C4, Julia series for general integer `f`).**
For every prime `p` and every integer sequence `a`, with `d = C(p,2) + 2`:
(a) `v_m ∈ ℤ_(p)` for all `2 ≤ m ≤ d - 1`;
(b) `p v_d ∈ ℤ_(p)` and `p v_d ≡ (J^p)(d, 1) (mod p)`;
(c) `v_d ∈ ℤ_(p)` if and only if `p ∣ a_2 a_p`, and otherwise `ν_p(v_d) = -1`. -/
theorem juliaSeries_padic_criterion (p : ℕ) (hp : p.Prime) (a : ℕ → ℤ) :
    let d := p.choose 2 + 2
    (∀ m, 2 ≤ m → m < d → IsPIntegral p (juliaCoeff a m)) ∧
    (IsPIntegral p ((p : ℚ) * juliaCoeff a d) ∧
      pMod p ((p : ℚ) * juliaCoeff a d) =
        (substMatrix a (d + 1) ^ p).map (Int.cast : ℤ → ZMod p)
          (Fin.last d) ⟨1, by dsimp [d]; omega⟩) ∧
    ((IsPIntegral p (juliaCoeff a d) ↔ (p : ℤ) ∣ a 2 * a p) ∧
      (¬ ((p : ℤ) ∣ a 2 * a p) → padicValRat p (juliaCoeff a d) = -1)) := by
  let _ : Fact p.Prime := ⟨hp⟩
  intro d
  have hd2 : 2 ≤ d := by dsimp [d]; omega
  have hd3 : 3 ≤ d := by
    have hp2 := hp.two_le
    have hch : 1 ≤ p.choose 2 := by
      rw [Nat.choose_two_right]
      have : 2 ≤ p * (p - 1) := by
        have := Nat.mul_le_mul hp2 (show 1 ≤ p - 1 by omega)
        omega
      omega
    dsimp [d]; omega
  -- Part (a): Lemma 14 with `m = 0`, `U = J_d`, and Theorem 1 (`substMatrix_pow_prime_eq_one`).
  have partA : ∀ m, 2 ≤ m → m < d → IsPIntegral p (juliaCoeff a m) := by
    have hcrit := (exp_log_unitriangular_criterion p d 0 hp (by omega) (substMatrix a d)
      (fun i => partialBell_diag a i.val)
      (fun i j hlt => partialBell_zero_of_lt a i.val j.val hlt)).mp
      (by simpa [pow_one] using substMatrix_pow_prime_eq_one p hp a)
    have hiff := (isPIntegral_matLog_substMatrix_iff p d 0 hp hd2 a).mp hcrit
    intro m hm2 hmd
    simpa [pow_zero, one_mul] using hiff m hm2 hmd
  -- Part (b), integrality of `p v_d`: `(J_{d+1}^p)^p ≡ I (mod p)` via Proposition 2 + `E_{d,1}^2 = 0`.
  have hJp2 : (substMatrix a (d + 1) ^ (p ^ 2)).map (Int.cast : ℤ → ZMod p) = 1 := by
    let M : Matrix (Fin (d + 1)) (Fin (d + 1)) (ZMod p) :=
      (substMatrix a (d + 1) ^ p).map (Int.cast : ℤ → ZMod p)
    let c : ZMod p := M (Fin.last d) ⟨1, by omega⟩
    let E : Matrix (Fin (d + 1)) (Fin (d + 1)) (ZMod p) :=
      fun i j => if i = Fin.last d ∧ j.val = 1 then c else 0
    have hM_eq : M = 1 + E := by
      ext i j
      by_cases hcor : i = Fin.last d ∧ j.val = 1
      · rcases hcor with ⟨rfl, hj⟩
        have hne : Fin.last d ≠ (⟨1, by omega⟩ : Fin (d + 1)) := fun e => by
          have := congrArg Fin.val e; simp at this; omega
        have hj_eq : j = ⟨1, by omega⟩ := Fin.ext hj
        rw [hj_eq, Matrix.add_apply, Matrix.one_apply_ne hne, zero_add]
        simp [E, c]
      · change M i j = (1 : Matrix (Fin (d + 1)) (Fin (d + 1)) (ZMod p)) i j + E i j
        simp only [E, ite_eq_right hcor, add_zero]
        exact substMatrix_succ_pow_prime_off_corner p hp a i j hcor
    have hE2 : E ^ 2 = 0 := by
      ext i j
      rw [pow_two, Matrix.mul_apply, Matrix.zero_apply]
      apply Finset.sum_eq_zero
      intro k _
      dsimp only [E]
      split_ifs with h1 h2
      · have hval := congrArg Fin.val h2.1
        simp only [Fin.val_last] at hval
        omega
      · simp
      · simp
      · simp
    have hEp : E ^ p = 0 := by
      obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le hp.two_le
      have hpow_eq : E ^ p = E ^ (2 + r) := congrArg (E ^ ·) hr
      rw [hpow_eq, pow_add, hE2, zero_mul]
    have hMp : M ^ p = 1 := by
      rw [hM_eq, add_pow_char_of_commute p (Commute.one_left E), one_pow, hEp, add_zero]
    rw [pow_two, pow_mul]
    change ((substMatrix a (d + 1) ^ p) ^ p).map (Int.castRingHom (ZMod p)) = 1
    rw [Matrix.map_pow]
    exact hMp
  have hpvd_int : IsPIntegral p ((p : ℚ) * juliaCoeff a d) := by
    have hcrit := (exp_log_unitriangular_criterion p (d + 1) 1 hp (by omega)
      (substMatrix a (d + 1))
      (fun i => partialBell_diag a i.val)
      (fun i j hlt => partialBell_zero_of_lt a i.val j.val hlt)).mp hJp2
    have hiff := (isPIntegral_matLog_substMatrix_iff p (d + 1) 1 hp (by omega) a).mp hcrit
    simpa [pow_one] using hiff d hd2 (Nat.lt_succ_self d)
  -- Part (b), congruence `p v_d ≡ (J^p)(d, 1) (mod p)`: split `L = L' + v_d E_{d,1}`.
  have hpvd_cong : pMod p ((p : ℚ) * juliaCoeff a d) =
      (substMatrix a (d + 1) ^ p).map (Int.cast : ℤ → ZMod p)
        (Fin.last d) ⟨1, by omega⟩ := by
    let L := matLog ((substMatrix a (d + 1)).map (Int.castRingHom ℚ))
    have hL_jet : L = jetDerivationMatrix (juliaCoeff a) (d + 1) :=
      (matLog_substMatrix_eq_jetDerivationMatrix a (d + 1) (by omega)).1
    let E : Matrix (Fin (d + 1)) (Fin (d + 1)) ℚ :=
      fun i j => if i = Fin.last d ∧ j.val = 1 then juliaCoeff a d else 0
    let L' : Matrix (Fin (d + 1)) (Fin (d + 1)) ℚ := L - E
    have hL_split : L = L' + E := by simp [L']
    have hL'_int : ∀ i j : Fin (d + 1), IsPIntegral p (L' i j) := by
      intro i j
      by_cases hcor : i = Fin.last d ∧ j.val = 1
      · rcases hcor with ⟨rfl, hj⟩
        have hj_eq : j = ⟨1, by omega⟩ := Fin.ext hj
        rw [hj_eq]
        have hLd1 : L (Fin.last d) ⟨1, by omega⟩ = juliaCoeff a d := by
          rw [hL_jet]; unfold jetDerivationMatrix
          rw [Finset.sum_eq_single (d, 0)]
          · simp
          · intro ab hab hne
            have hs : ab.1 + ab.2 = d := by
              simpa only [Fin.val_last] using Finset.HasAntidiagonal.mem_antidiagonal.mp hab
            have hnz : ab.2 ≠ 0 := fun e => hne (Prod.ext (by omega) e)
            simp [hnz]
          · simp
        change IsPIntegral p (L (Fin.last d) ⟨1, by omega⟩ - E (Fin.last d) ⟨1, by omega⟩)
        have hE_eq : E (Fin.last d) ⟨1, by omega⟩ = juliaCoeff a d := by simp [E]
        rw [hLd1, hE_eq, sub_self]
        exact isPIntegral_zero p hp
      · change IsPIntegral p (L i j - E i j)
        simp only [E, ite_eq_right hcor, sub_zero, hL_jet]
        unfold jetDerivationMatrix
        refine isPIntegral_sum hp _ _ fun ab hab => ?_
        have hs := Finset.HasAntidiagonal.mem_antidiagonal.mp hab
        split_ifs with hcol
        · by_cases hab2 : 2 ≤ ab.1
          · have hlt : ab.1 < d := by
              have hi := i.isLt
              by_contra! hge
              have hi_eq : i.val = d := by omega
              have hj_eq : j.val = 1 := by omega
              exact hcor ⟨Fin.ext hi_eq, hj_eq⟩
            exact isPIntegral_mul hp (isPIntegral_natCast p hp _) (partA ab.1 hab2 hlt)
          · rcases (by omega : ab.1 = 0 ∨ ab.1 = 1) with h0 | h1
            · rw [h0, juliaCoeff_zero, mul_zero]; exact isPIntegral_zero p hp
            · rw [h1, juliaCoeff_one, mul_zero]; exact isPIntegral_zero p hp
        · exact isPIntegral_zero p hp
    have hL'_strict : ∀ i j : Fin (d + 1), i.val ≤ j.val → L' i j = 0 := by
      intro i j hij
      have hL0 : L i j = 0 := by
        rw [hL_jet]; exact jetDerivationMatrix_strict _ (juliaCoeff_zero a) (juliaCoeff_one a) _ i j hij
      have hE0 : E i j = 0 := by
        dsimp only [E]
        rw [ite_eq_right]; rintro ⟨rfl, hj⟩; simp at hij; omega
      simp [L', hL0, hE0]
    have hL'_col0 : ∀ i : Fin (d + 1), L' i ⟨0, by omega⟩ = 0 := by
      intro i
      have hL0 : L i ⟨0, by omega⟩ = 0 := by rw [hL_jet]; unfold jetDerivationMatrix; simp
      have hE0 : E i ⟨0, by omega⟩ = 0 := by dsimp only [E]; simp
      change L i ⟨0, by omega⟩ - E i ⟨0, by omega⟩ = 0
      rw [hL0, hE0, sub_zero]
    have hEL' : E * L' = 0 := by
      ext i j
      rw [Matrix.mul_apply, Matrix.zero_apply]
      apply Finset.sum_eq_zero
      intro k _
      dsimp only [E]
      split_ifs with h1
      · by_cases hj0 : j.val = 0
        · have hj : j = ⟨0, by omega⟩ := Fin.ext hj0
          rw [hj, hL'_col0, mul_zero]
        · rw [hL'_strict k j (by omega), mul_zero]
      · rw [zero_mul]
    have hL'E : L' * E = 0 := by
      ext i j
      rw [Matrix.mul_apply, Matrix.zero_apply]
      apply Finset.sum_eq_zero
      intro k _
      dsimp only [E]
      split_ifs with h1
      · rcases h1 with ⟨rfl, _⟩
        rw [hL'_strict i (Fin.last d) (Nat.le_of_lt_succ i.isLt), zero_mul]
      · rw [mul_zero]
    have hE2 : E * E = 0 := by
      ext i j
      rw [Matrix.mul_apply, Matrix.zero_apply]
      apply Finset.sum_eq_zero
      intro k _
      dsimp only [E]
      split_ifs with h1 h2
      · have hval := congrArg Fin.val h2.1
        simp only [Fin.val_last] at hval; omega
      · simp
      · simp
      · simp
    have hL_pow : ∀ k : ℕ, 2 ≤ k → L ^ k = L' ^ k := by
      intro k hk
      obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hk
      induction r with
      | zero =>
        simp only [add_zero, pow_two, hL_split, mul_add, add_mul, hL'E, hEL', hE2, add_zero]
      | succ r ih =>
        rw [show 2 + (r + 1) = (2 + r) + 1 by omega, pow_succ, ih (by omega), pow_succ, hL_split,
          mul_add]
        have hkill : L' ^ (2 + r) * E = 0 := by
          rw [show 2 + r = (1 + r) + 1 by omega, pow_succ, Matrix.mul_assoc, hL'E, Matrix.mul_zero]
        rw [hkill, add_zero]
    have hL'_pow_int : ∀ k i j, IsPIntegral p ((L' ^ k) i j) := by
      intro k
      induction k with
      | zero =>
        intro i j; simp only [pow_zero, Matrix.one_apply]
        split_ifs <;> [exact isPIntegral_one p hp; exact isPIntegral_zero p hp]
      | succ k ih =>
        intro i j; rw [pow_succ, Matrix.mul_apply]
        exact isPIntegral_sum hp _ _ fun t _ => isPIntegral_mul hp (ih i t) (hL'_int t j)
    have hLnil : L ^ (d + 1) = 0 := by
      rw [hL_jet]
      exact Matrix.ext fun i j => matrix_pow_entry_zero_of_rank _ Fin.val
        (jetDerivationMatrix_strict _ (juliaCoeff_zero a) (juliaCoeff_one a) _) _ i j
        (by have := i.isLt; omega)
    have hpLnil : ((p : ℚ) • L) ^ (d + 1) = 0 := by rw [smul_pow, hLnil, smul_zero]
    have hJp_exp : (substMatrix a (d + 1) ^ p).map (Int.castRingHom ℚ) =
        IsNilpotent.exp ((p : ℚ) • L) := by
      rw [Matrix.map_pow, ← (matLog_substMatrix_eq_jetDerivationMatrix a (d + 1) (by omega)).2,
        ← hL_jet, ← jet_exp_nsmul L ⟨d + 1, hLnil⟩ p, ← Nat.cast_smul_eq_nsmul ℚ]
    have hcor_eq : (((substMatrix a (d + 1) ^ p) (Fin.last d) ⟨1, by omega⟩ : ℤ) : ℚ) -
        (p : ℚ) * juliaCoeff a d =
        (p : ℚ) * ∑ k ∈ Finset.Ico 2 (d + 1),
          ((p : ℚ) ^ (k - 1) / (k.factorial : ℚ)) * ((L' ^ k) (Fin.last d) ⟨1, by omega⟩) := by
      have hexp := congrArg (fun M : Matrix (Fin (d + 1)) (Fin (d + 1)) ℚ =>
        M (Fin.last d) ⟨1, by omega⟩) hJp_exp
      rw [IsNilpotent.exp_eq_sum hpLnil, Matrix.sum_apply, Finset.sum_range_succ' _ d] at hexp
      have hsplit_d : ∑ k ∈ Finset.range d,
          ((((k + 1).factorial : ℚ)⁻¹ • ((p : ℚ) • L) ^ (k + 1)) (Fin.last d) ⟨1, by omega⟩) =
          ∑ k ∈ Finset.range (d - 1),
            ((((k + 1 + 1).factorial : ℚ)⁻¹ • ((p : ℚ) • L) ^ (k + 1 + 1))
              (Fin.last d) ⟨1, by omega⟩) +
          ((((0 + 1).factorial : ℚ)⁻¹ • ((p : ℚ) • L) ^ (0 + 1)) (Fin.last d) ⟨1, by omega⟩) := by
        conv_lhs => arg 1; rw [show d = (d - 1) + 1 by omega]
        exact Finset.sum_range_succ' _ (d - 1)
      rw [hsplit_d] at hexp
      have hne : Fin.last d ≠ (⟨1, by omega⟩ : Fin (d + 1)) := fun e => by
        have := congrArg Fin.val e; simp at this; omega
      have hLd1 : L (Fin.last d) ⟨1, by omega⟩ = juliaCoeff a d := by
        rw [hL_jet]; unfold jetDerivationMatrix
        rw [Finset.sum_eq_single (d, 0)]
        · simp
        · intro ab hab hne'
          have hs : ab.1 + ab.2 = d := by
            simpa only [Fin.val_last] using Finset.HasAntidiagonal.mem_antidiagonal.mp hab
          have hnz : ab.2 ≠ 0 := fun e => hne' (Prod.ext (by omega) e); simp [hnz]
        · simp
      have hsum_eq : ∑ k ∈ Finset.range (d - 1),
          (((k + 1 + 1).factorial : ℚ)⁻¹ * (((p : ℚ) • L) ^ (k + 1 + 1))
            (Fin.last d) ⟨1, by omega⟩) =
          (p : ℚ) * ∑ k ∈ Finset.Ico 2 (d + 1),
            ((p : ℚ) ^ (k - 1) / (k.factorial : ℚ)) * ((L' ^ k) (Fin.last d) ⟨1, by omega⟩) := by
        rw [Finset.mul_sum, Finset.sum_Ico_eq_sum_range]
        rw [show d + 1 - 2 = d - 1 by omega]
        apply Finset.sum_congr rfl
        intro k _
        have hge2 : 2 ≤ k + 2 := by omega
        rw [smul_pow, show k + 1 + 1 = k + 2 by omega, hL_pow (k + 2) hge2,
          Matrix.smul_apply, smul_eq_mul, Nat.add_comm 2 k,
          show k + 2 - 1 = k + 1 by omega, pow_succ']
        ring
      simp only [Matrix.map_apply, Int.coe_castRingHom, zero_add, Nat.factorial_zero,
        Nat.factorial_one, Nat.cast_one, inv_one, pow_zero, pow_one, Matrix.one_apply_ne hne,
        Matrix.smul_apply, smul_eq_mul, hLd1, one_mul, mul_zero, add_zero] at hexp
      linarith [hexp, hsum_eq]
    have hdiff_div : IsPIntegral p
        (((((substMatrix a (d + 1) ^ p) (Fin.last d) ⟨1, by omega⟩ : ℤ) : ℚ) -
          (p : ℚ) * juliaCoeff a d) / (p : ℚ)) := by
      have hp_ne : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
      rw [hcor_eq, mul_div_cancel_left₀ _ hp_ne]
      refine isPIntegral_sum hp _ _ fun k hk => ?_
      have hk2 : 2 ≤ k := (Finset.mem_Ico.mp hk).1
      exact isPIntegral_mul hp (isPIntegral_pow_pred_div_factorial hp (by omega))
        (hL'_pow_int k (Fin.last d) ⟨1, by omega⟩)
    have hcor_int := isPIntegral_intCast p hp
      ((substMatrix a (d + 1) ^ p) (Fin.last d) ⟨1, by omega⟩)
    have hsub_int := isPIntegral_sub hp hcor_int hpvd_int
    have h0 := (pMod_eq_zero_iff_div_pIntegral hp hsub_int).mpr hdiff_div
    rw [pMod_sub hp hcor_int hpvd_int, pMod_intCast, sub_eq_zero] at h0
    exact h0.symm
  -- Part (c): combine (b) with Proposition 2 and Theorem 3 (`substMatrix_succ_pow_prime_eq_one_iff`).
  have partC_iff : IsPIntegral p (juliaCoeff a d) ↔ (p : ℤ) ∣ a 2 * a p := by
    have hp_ne : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
    have hdiv_eq : ((p : ℚ) * juliaCoeff a d) / (p : ℚ) = juliaCoeff a d :=
      mul_div_cancel_left₀ _ hp_ne
    rw [← hdiv_eq, ← pMod_eq_zero_iff_div_pIntegral hp hpvd_int, hpvd_cong,
      ← substMatrix_succ_pow_prime_eq_one_iff p hp a]
    constructor
    · intro hcor0
      ext i j
      by_cases hcor : i = Fin.last d ∧ j.val = 1
      · rcases hcor with ⟨rfl, hj⟩
        have hne : Fin.last d ≠ (⟨1, by omega⟩ : Fin (d + 1)) := fun e => by
          have := congrArg Fin.val e; simp at this; omega
        have hj_eq : j = ⟨1, by omega⟩ := Fin.ext hj
        rw [hj_eq]
        rw [Matrix.one_apply_ne hne]
        exact hcor0
      · exact substMatrix_succ_pow_prime_off_corner p hp a i j hcor
    · intro heq1
      have h := congrArg (fun M : Matrix (Fin (d + 1)) (Fin (d + 1)) (ZMod p) =>
        M (Fin.last d) ⟨1, by omega⟩) heq1
      have hne : Fin.last d ≠ (⟨1, by omega⟩ : Fin (d + 1)) := fun e => by
        have := congrArg Fin.val e; simp at this; omega
      simpa [Matrix.one_apply_ne hne] using h
  have partC_val : ¬ ((p : ℤ) ∣ a 2 * a p) → padicValRat p (juliaCoeff a d) = -1 := by
    intro hndvd
    have hnotint : ¬ IsPIntegral p (juliaCoeff a d) := fun h => hndvd (partC_iff.mp h)
    have hvd_ne : juliaCoeff a d ≠ 0 := fun hz => hnotint (hz ▸ isPIntegral_zero p hp)
    have hp_ne : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
    have hval_lt : padicValRat p (juliaCoeff a d) < 0 := by
      by_contra! hge
      exact hnotint ((isPIntegral_iff_padicValRat hp _).mpr (Or.inr hge))
    have hval_mul_ge : 0 ≤ padicValRat p ((p : ℚ) * juliaCoeff a d) := by
      have hpvd_ne : (p : ℚ) * juliaCoeff a d ≠ 0 := mul_ne_zero hp_ne hvd_ne
      exact ((isPIntegral_iff_padicValRat hp _).mp hpvd_int).resolve_left hpvd_ne
    rw [padicValRat.mul hp_ne hvd_ne, padicValRat.self hp.one_lt] at hval_mul_ge
    omega
  exact ⟨partA, ⟨hpvd_int, hpvd_cong⟩, ⟨partC_iff, partC_val⟩⟩

/-- Exponential series `e^x = ∑ x^n / n!` in `PowerSeries ℚ`. -/
def expQ : PowerSeries ℚ := PowerSeries.mk fun n => ((n.factorial : ℚ))⁻¹

/-- The series `e^x - 1 = ∑_{n ≥ 1} x^n / n!` in `PowerSeries ℚ`. -/
def expMinusOneQ : PowerSeries ℚ := expQ - 1

/-- The Stirling iterative logarithm `v = ∑_{m ≥ 2} v_m x^m / m!` in `PowerSeries ℚ`. -/
def stirlingIterLog : PowerSeries ℚ :=
  PowerSeries.mk fun m => juliaCoeff (fun _ => 1) m / (m.factorial : ℚ)

private theorem expMinusOneQ_eq_bellColumn : expMinusOneQ = bellColumn (fun _ => 1) 1 := by
  ext n
  cases n with
  | zero => simp [expMinusOneQ, expQ, bellColumn, partialBell]
  | succ n =>
    simp [expMinusOneQ, expQ, bellColumn, partialBell_column_one, substCoeff]

private theorem coeff_subst_expMinusOneQ (w : PowerSeries ℚ) (n : ℕ) :
    coeff n (w.subst expMinusOneQ) * (n.factorial : ℚ) =
      ∑ m ∈ Finset.range (n + 1),
        (Nat.stirlingSecond n m : ℚ) * (coeff m w * (m.factorial : ℚ)) := by
  have hsub : HasSubst expMinusOneQ := HasSubst.of_constantCoeff_zero' (by
    rw [← coeff_zero_eq_constantCoeff_apply]
    simp [expMinusOneQ, expQ])
  have hpow : ∀ m, coeff n (expMinusOneQ ^ m) * (n.factorial : ℚ) =
      (Nat.stirlingSecond n m : ℚ) * (m.factorial : ℚ) := by
    intro m
    rw [expMinusOneQ_eq_bellColumn, ← bellColumn_mul_factorial, coeff_mul_C, bellColumn, coeff_mk,
      partialBell_ones]
    have hfn : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    push_cast
    field_simp [hfn]
  rw [coeff_subst' hsub, finsum_eq_sum_of_support_subset _ (s := Finset.range (n + 1)),
    Finset.sum_mul]
  · apply Finset.sum_congr rfl
    intro m _
    rw [smul_eq_mul, mul_assoc, hpow m]
    ring
  · intro m hm
    by_contra hlt
    have hgt : n < m := by simpa using hlt
    apply hm
    dsimp only
    have h0 := hpow m
    rw [Nat.stirlingSecond_eq_zero_of_lt hgt, Nat.cast_zero, zero_mul] at h0
    have hfn : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    have hc0 : coeff n (expMinusOneQ ^ m) = 0 := (mul_eq_zero.mp h0).resolve_right hfn
    rw [hc0, smul_zero]

private theorem coeff_expQ_mul (w : PowerSeries ℚ) (n : ℕ) :
    coeff n (expQ * w) * (n.factorial : ℚ) =
      ∑ m ∈ Finset.range (n + 1),
        (n.choose m : ℚ) * (coeff m w * (m.factorial : ℚ)) := by
  rw [coeff_mul, Finset.sum_mul]
  have hbij : ∑ ab ∈ Finset.HasAntidiagonal.antidiagonal n,
        coeff ab.1 expQ * coeff ab.2 w * (n.factorial : ℚ) =
      ∑ m ∈ Finset.range (n + 1), coeff (n - m) expQ * coeff m w * (n.factorial : ℚ) := by
    refine Finset.sum_bij (fun ab _ => ab.2) ?_ ?_ ?_ ?_
    · intro ab hab; have hs := Finset.HasAntidiagonal.mem_antidiagonal.mp hab
      exact Finset.mem_range.mpr (by omega)
    · intro a ha b hb h; have hsa := Finset.HasAntidiagonal.mem_antidiagonal.mp ha
      have hsb := Finset.HasAntidiagonal.mem_antidiagonal.mp hb; exact Prod.ext (by omega) h
    · intro m hm; have hmn := Finset.mem_range.mp hm
      exact ⟨(n - m, m), Finset.HasAntidiagonal.mem_antidiagonal.mpr (by omega), rfl⟩
    · intro ab hab; have hs := Finset.HasAntidiagonal.mem_antidiagonal.mp hab
      rw [show n - ab.2 = ab.1 by omega]
  rw [hbij]
  apply Finset.sum_congr rfl
  intro m hm
  have hmn : m ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
  rw [expQ, coeff_mk]
  have hbin := Nat.choose_mul_factorial_mul_factorial hmn
  have hbin_q : (n.choose m : ℚ) * (m.factorial : ℚ) * ((n - m).factorial : ℚ) =
      (n.factorial : ℚ) := by exact_mod_cast hbin
  have hf_ne : ((n - m).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  field_simp [hf_ne]
  linear_combination -(coeff m w) * hbin_q

/-- **Corollary 21 (C6, Iterative logarithm of `e^x - 1`).**
There is a unique formal power series `v = ∑_{m ≥ 2} v_m x^m / m! ∈ x^2 ℚ[[x]]` satisfying
`v(e^x - 1) = e^x v(x)` and `v_2 = 1`; it equals `stirlingIterLog` (the Julia series of `e^x - 1`),
with `v_2 = 1`, `v_3 = -1/2`, `v_4 = 1/2`. Moreover, for every prime `p`, the least `m ≥ 2`
with `ν_p(v_m) < 0` is `d = C(p,2) + 2`, and `ν_p(v_d) = -1`. -/
theorem stirling_iterlog_unique_and_first_pole :
    (coeff 0 stirlingIterLog = 0 ∧ coeff 1 stirlingIterLog = 0 ∧
      2 * coeff 2 stirlingIterLog = 1 ∧
      stirlingIterLog.subst expMinusOneQ = expQ * stirlingIterLog) ∧
    (∀ w : PowerSeries ℚ,
      coeff 0 w = 0 → coeff 1 w = 0 → 2 * coeff 2 w = 1 →
      w.subst expMinusOneQ = expQ * w → w = stirlingIterLog) ∧
    (juliaCoeff (fun _ => 1) 2 = 1 ∧
      juliaCoeff (fun _ => 1) 3 = -(1 / 2 : ℚ) ∧
      juliaCoeff (fun _ => 1) 4 = (1 / 2 : ℚ)) ∧
    (∀ p : ℕ, p.Prime →
      (∀ m, 2 ≤ m → m < p.choose 2 + 2 →
        IsPIntegral p (juliaCoeff (fun _ => 1) m) ∧
          (juliaCoeff (fun _ => 1) m = 0 ∨ 0 ≤ padicValRat p (juliaCoeff (fun _ => 1) m))) ∧
      padicValRat p (juliaCoeff (fun _ => 1) (p.choose 2 + 2)) = -1) := by
  let a1 : ℕ → ℤ := fun _ => 1
  -- Step 1: Julia functional equation `stirlingIterLog(e^x - 1) = e^x * stirlingIterLog`
  -- from commutation `S * L = L * S` where `L = log S = jetDerivationMatrix (juliaCoeff a1)`.
  have hfeq : stirlingIterLog.subst expMinusOneQ = expQ * stirlingIterLog := by
    ext n
    have hfn : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    apply mul_right_cancel₀ hfn
    rw [coeff_subst_expMinusOneQ, coeff_expQ_mul]
    have hcm : ∀ m, coeff m stirlingIterLog * (m.factorial : ℚ) = juliaCoeff a1 m := by
      intro m
      rw [stirlingIterLog, coeff_mk]
      have hfm : (m.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
      exact div_mul_cancel₀ _ hfm
    simp_rw [hcm]
    by_cases hn2 : n < 2
    · rcases (by omega : n = 0 ∨ n = 1) with rfl | rfl
      · simp [juliaCoeff_zero]
      · simp [Finset.sum_range_succ, juliaCoeff_zero, juliaCoeff_one]
    push Not at hn2
    let N := n + 1
    let S := (substMatrix a1 N).map (Int.castRingHom ℚ)
    let L := matLog S
    have hL_eq : L = jetDerivationMatrix (juliaCoeff a1) N :=
      (matLog_substMatrix_eq_jetDerivationMatrix a1 N (by omega)).1
    have hS_exp : S = IsNilpotent.exp L := by
      rw [hL_eq]; exact ((matLog_substMatrix_eq_jetDerivationMatrix a1 N (by omega)).2).symm
    have hLnil : L ^ N = 0 := by
      rw [hL_eq]
      exact Matrix.ext fun i j => matrix_pow_entry_zero_of_rank _ Fin.val
        (jetDerivationMatrix_strict _ (juliaCoeff_zero a1) (juliaCoeff_one a1) _) _ i j
        (by have := i.isLt; omega)
    have hcomm : S * L = L * S := by
      rw [hS_exp, IsNilpotent.exp_eq_sum hLnil, Finset.sum_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      rw [smul_mul_assoc, mul_smul_comm, ← pow_succ, ← pow_succ']
    have hent := congrArg (fun M : Matrix (Fin N) (Fin N) ℚ => M ⟨n, by omega⟩ ⟨1, by omega⟩) hcomm
    rw [Matrix.mul_apply, Matrix.mul_apply] at hent
    have hlhs : (∑ k : Fin N, S ⟨n, by omega⟩ k * L k ⟨1, by omega⟩) =
        ∑ m ∈ Finset.range (n + 1), (Nat.stirlingSecond n m : ℚ) * juliaCoeff a1 m := by
      have hrewrite : (∑ k : Fin N, S ⟨n, by omega⟩ k * L k ⟨1, by omega⟩) =
          ∑ k : Fin N,
            (if h : k.val < N then S ⟨n, by omega⟩ ⟨k.val, h⟩ * L ⟨k.val, h⟩ ⟨1, by omega⟩ else 0) :=
        Finset.sum_congr rfl fun k _ => by rw [dite_eq_left k.isLt]
      rw [hrewrite, Fin.sum_univ_eq_sum_range (fun m =>
        if h : m < N then S ⟨n, by omega⟩ ⟨m, h⟩ * L ⟨m, h⟩ ⟨1, by omega⟩ else 0) N]
      apply Finset.sum_congr rfl
      intro m hm
      have hmN : m < N := by have := Finset.mem_range.mp hm; omega
      rw [dite_eq_left hmN]
      have hS_nm : S ⟨n, by omega⟩ ⟨m, hmN⟩ = (Nat.stirlingSecond n m : ℚ) := by
        simp [S, substMatrix, a1, partialBell_ones]
      have hL_m1 : L ⟨m, hmN⟩ ⟨1, by omega⟩ = juliaCoeff a1 m := by
        rw [hL_eq]; unfold jetDerivationMatrix
        rw [Finset.sum_eq_single (m, 0)]
        · simp
        · intro ab hab hne; have hs : ab.1 + ab.2 = m := Finset.HasAntidiagonal.mem_antidiagonal.mp hab
          have hnz : ab.2 ≠ 0 := fun e => hne (Prod.ext (by omega) e); simp [hnz]
        · simp
      rw [hS_nm, hL_m1]
    have hrhs : (∑ k : Fin N, L ⟨n, by omega⟩ k * S k ⟨1, by omega⟩) =
        ∑ m ∈ Finset.range (n + 1), (n.choose m : ℚ) * juliaCoeff a1 m := by
      have hS_k1 : ∀ k : Fin N, S k ⟨1, by omega⟩ = if k.val = 0 then 0 else 1 := by
        intro k
        simp only [S, Matrix.map_apply, Int.coe_castRingHom, substMatrix, Matrix.of_apply, a1,
          partialBell_ones]
        cases hk : k.val with
        | zero => simp [Nat.stirlingSecond]
        | succ m => simp [Nat.stirlingSecond_one_right]
      simp_rw [hS_k1, hL_eq]
      unfold jetDerivationMatrix
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      have h1 : ∀ ab ∈ Finset.HasAntidiagonal.antidiagonal n,
          (∑ k : Fin N, (if ab.2 + 1 = k.val then (n.choose ab.1 : ℚ) * juliaCoeff a1 ab.1 else 0) *
            (if k.val = 0 then (0 : ℚ) else 1)) =
            (n.choose ab.1 : ℚ) * juliaCoeff a1 ab.1 := by
        intro ab hab
        have hs := Finset.HasAntidiagonal.mem_antidiagonal.mp hab
        by_cases hlt : ab.2 + 1 < N
        · rw [Finset.sum_eq_single ⟨ab.2 + 1, hlt⟩]
          · simp
          · intro k _ hk
            have hne : ab.2 + 1 ≠ k.val := fun e => hk (Fin.ext e.symm)
            simp [hne]
          · simp
        · have hab0 : ab.1 = 0 := by omega
          rw [hab0, juliaCoeff_zero, mul_zero]
          apply Finset.sum_eq_zero
          intro k _
          have hne : ab.2 + 1 ≠ k.val := by have := k.isLt; omega
          simp [hne]
      rw [Finset.sum_congr rfl h1]
      refine Finset.sum_bij (fun ab _ => ab.1) ?_ ?_ ?_ ?_
      · intro ab hab; have hs := Finset.HasAntidiagonal.mem_antidiagonal.mp hab
        exact Finset.mem_range.mpr (by omega)
      · intro a ha b hb h; have hsa := Finset.HasAntidiagonal.mem_antidiagonal.mp ha
        have hsb := Finset.HasAntidiagonal.mem_antidiagonal.mp hb; exact Prod.ext h (by omega)
      · intro m hm; have hmn := Finset.mem_range.mp hm
        exact ⟨(m, n - m), Finset.HasAntidiagonal.mem_antidiagonal.mpr (by omega), rfl⟩
      · intro _ _; rfl
    exact hlhs.symm.trans (hent.trans hrhs)
  -- Step 2: Value `juliaCoeff a1 2 = 1`, `3 = -1/2`, `4 = 1/2`.
  have hv2 : juliaCoeff a1 2 = 1 := by
    have hlog := (matLog_substMatrix_eq_jetDerivationMatrix a1 3 (by omega)).1
    have hcol : matLog ((substMatrix a1 3).map (Int.castRingHom ℚ)) ⟨2, by omega⟩ ⟨1, by omega⟩ =
        juliaCoeff a1 2 := rfl
    rw [← hcol]
    unfold matLog
    have hico : Finset.Ico 1 3 = {1, 2} := by decide
    rw [hico, Finset.sum_pair (by decide : 1 ≠ 2)]
    have h3 : (substMatrix a1 3).map (Int.castRingHom ℚ) =
        !![1, 0, 0; 0, 1, 0; 0, 1, 1] := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [substMatrix, a1, partialBell_ones, Nat.stirlingSecond]
    rw [h3]
    simp [pow_two, Matrix.mul_apply, Fin.sum_univ_three]
  -- Step 3: Recurrence for any solution of `w(e^x - 1) = e^x w(x)` determines `w_m` uniquely.
  have hrec : ∀ (w : PowerSeries ℚ), w.subst expMinusOneQ = expQ * w → ∀ n : ℕ,
      ∑ m ∈ Finset.range (n + 1),
        ((Nat.stirlingSecond n m : ℚ) - (n.choose m : ℚ)) * (coeff m w * (m.factorial : ℚ)) = 0 := by
    intro w hw n
    have hn := congrArg (fun f : PowerSeries ℚ => coeff n f * (n.factorial : ℚ)) hw
    rw [coeff_subst_expMinusOneQ, coeff_expQ_mul] at hn
    have hsub := sub_eq_zero.mpr hn
    rw [← Finset.sum_sub_distrib] at hsub
    convert hsub using 2 with m _
    ring
  have hstirling_pred : ∀ n : ℕ, 1 ≤ n →
      (Nat.stirlingSecond n (n - 1) : ℚ) - (n.choose (n - 1) : ℚ) =
        ((n : ℚ) * ((n : ℚ) - 3)) / 2 := by
    intro n hn
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel]
    have hs : (Nat.stirlingSecond (k + 1) k : ℤ) = ((k + 1).choose 2 : ℤ) := by
      rw [← partialBell_ones, partialBell_one_pair a1 k, mul_one]
    have hs_q : (Nat.stirlingSecond (k + 1) k : ℚ) = ((k + 1).choose 2 : ℚ) := by
      exact_mod_cast hs
    have hc_q : ((k + 1).choose k : ℚ) = ((k + 1 : ℕ) : ℚ) := by
      rw [Nat.choose_symm_add, Nat.choose_one_right]
    have hch2 : ((k + 1).choose 2 : ℚ) * 2 = ((k + 1 : ℕ) : ℚ) * (k : ℚ) := by
      have hnat : (k + 1).choose 2 * 2 = (k + 1) * k := by
        rw [Nat.choose_two_right, Nat.add_sub_cancel]
        have heven : 2 ∣ (k + 1) * k := by
          rcases Nat.even_or_odd k with ⟨t, rfl⟩ | ⟨t, rfl⟩
          · exact ⟨(t + t + 1) * t, by ring⟩
          · exact ⟨(t + 1) * (2 * t + 1), by ring⟩
        exact Nat.div_mul_cancel heven
      exact_mod_cast hnat
    rw [hs_q, hc_q]
    push_cast at hch2 ⊢
    linarith [hch2]
  have huniq : ∀ w : PowerSeries ℚ,
      coeff 0 w = 0 → coeff 1 w = 0 → 2 * coeff 2 w = 1 →
      w.subst expMinusOneQ = expQ * w → w = stirlingIterLog := by
    intro w w0 w1 w2 hw
    have hcoeff_eq : ∀ m : ℕ, coeff m w * (m.factorial : ℚ) = juliaCoeff a1 m := by
      intro m
      induction m using Nat.strong_induction_on with
      | h m ih =>
        rcases (by omega : m = 0 ∨ m = 1 ∨ m = 2 ∨ 3 ≤ m) with rfl | rfl | rfl | hm3
        · simp [w0, juliaCoeff_zero]
        · simp [w1, juliaCoeff_one]
        · rw [hv2, show Nat.factorial 2 = 2 by decide]; push_cast; linarith
        · let n := m + 1
          have hnw := hrec w hw n
          have hnv := hrec stirlingIterLog hfeq n
          have hcm : ∀ t, coeff t stirlingIterLog * (t.factorial : ℚ) = juliaCoeff a1 t := by
            intro t; rw [stirlingIterLog, coeff_mk]
            exact div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero t))
          simp_rw [hcm] at hnv
          have hdiff : ∑ t ∈ Finset.range (n + 1),
              ((Nat.stirlingSecond n t : ℚ) - (n.choose t : ℚ)) *
                (coeff t w * (t.factorial : ℚ) - juliaCoeff a1 t) = 0 := by
            have h := congrArg₂ (· - ·) hnw hnv
            rw [sub_self, ← Finset.sum_sub_distrib] at h
            convert h using 2 with t _
            ring
          rw [Finset.sum_range_succ, Nat.stirlingSecond_self, Nat.choose_self, sub_self,
            zero_mul, add_zero, Finset.sum_range_succ] at hdiff
          have hearlier : ∑ t ∈ Finset.range m,
              ((Nat.stirlingSecond n t : ℚ) - (n.choose t : ℚ)) *
                (coeff t w * (t.factorial : ℚ) - juliaCoeff a1 t) = 0 := by
            apply Finset.sum_eq_zero
            intro t ht
            rw [ih t (Finset.mem_range.mp ht), sub_self, mul_zero]
          change _ + ((Nat.stirlingSecond n m : ℚ) - (n.choose m : ℚ)) *
            (coeff m w * (m.factorial : ℚ) - juliaCoeff a1 m) = 0 at hdiff
          rw [hearlier, zero_add] at hdiff
          have hlead_ne : (Nat.stirlingSecond n m : ℚ) - (n.choose m : ℚ) ≠ 0 := by
            have hsp := hstirling_pred n (by omega)
            rw [show n - 1 = m by omega] at hsp
            rw [hsp]
            have hn4 : (4 : ℚ) ≤ (n : ℚ) := by exact_mod_cast (show 4 ≤ n by omega)
            have hpos : (0 : ℚ) < (n : ℚ) * ((n : ℚ) - 3) / 2 := by nlinarith
            exact hpos.ne'
          exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left hlead_ne)
    ext m
    have hfm : (m.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    rw [stirlingIterLog, coeff_mk, ← hcoeff_eq m, mul_div_cancel_right₀ _ hfm]
  -- Step 4: Exact `v_3 = -1/2` and `v_4 = 1/2` from the `n = 4` and `n = 5` recurrence rows.
  have hv3 : juliaCoeff a1 3 = -(1 / 2 : ℚ) := by
    have h4 := hrec stirlingIterLog hfeq 4
    have hcm : ∀ t, coeff t stirlingIterLog * (t.factorial : ℚ) = juliaCoeff a1 t := by
      intro t; rw [stirlingIterLog, coeff_mk]
      exact div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero t))
    simp_rw [hcm] at h4
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_one] at h4
    have hs42 : Nat.stirlingSecond 4 2 = 7 := by decide
    have hs43 : Nat.stirlingSecond 4 3 = 6 := by decide
    have hs44 : Nat.stirlingSecond 4 4 = 1 := by decide
    have hc42 : Nat.choose 4 2 = 6 := by decide
    have hc43 : Nat.choose 4 3 = 4 := by decide
    have hc44 : Nat.choose 4 4 = 1 := by decide
    rw [juliaCoeff_zero, juliaCoeff_one, hv2, hs42, hs43, hs44, hc42, hc43, hc44] at h4
    norm_num at h4
    linarith
  have hv4 : juliaCoeff a1 4 = (1 / 2 : ℚ) := by
    have h5 := hrec stirlingIterLog hfeq 5
    have hcm : ∀ t, coeff t stirlingIterLog * (t.factorial : ℚ) = juliaCoeff a1 t := by
      intro t; rw [stirlingIterLog, coeff_mk]
      exact div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero t))
    simp_rw [hcm] at h5
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at h5
    have hs52 : Nat.stirlingSecond 5 2 = 15 := by decide
    have hs53 : Nat.stirlingSecond 5 3 = 25 := by decide
    have hs54 : Nat.stirlingSecond 5 4 = 10 := by decide
    have hs55 : Nat.stirlingSecond 5 5 = 1 := by decide
    have hc52 : Nat.choose 5 2 = 10 := by decide
    have hc53 : Nat.choose 5 3 = 10 := by decide
    have hc54 : Nat.choose 5 4 = 5 := by decide
    have hc55 : Nat.choose 5 5 = 1 := by decide
    rw [juliaCoeff_zero, juliaCoeff_one, hv2, hv3, hs52, hs53, hs54, hs55,
      hc52, hc53, hc54, hc55] at h5
    norm_num at h5
    linarith
  -- Step 5: First pole and valuation `-1` from Corollary 15 at `a = 1`.
  refine ⟨⟨?_, ?_, ?_, hfeq⟩, huniq, ⟨hv2, hv3, hv4⟩, ?_⟩
  · simp [stirlingIterLog, juliaCoeff_zero]
  · simp [stirlingIterLog, juliaCoeff_one]
  · simp only [stirlingIterLog, coeff_mk, show Nat.factorial 2 = 2 by decide]
    change 2 * (juliaCoeff a1 2 / 2) = 1
    rw [hv2]; norm_num
  · intro p hp
    have hJ := juliaSeries_padic_criterion p hp a1
    have hndvd : ¬ ((p : ℤ) ∣ a1 2 * a1 p) := by
      simp only [a1, mul_one]
      intro hd
      exact hp.not_dvd_one (by exact_mod_cast hd)
    refine ⟨fun m hm2 hmd => ?_, hJ.2.2.2 hndvd⟩
    have hint := hJ.1 m hm2 hmd
    exact ⟨hint, (isPIntegral_iff_padicValRat hp _).mp hint⟩

end EveryIntegerSubstitutionMatrixHasPThPower
