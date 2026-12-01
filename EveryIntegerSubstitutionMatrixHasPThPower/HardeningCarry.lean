/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import EveryIntegerSubstitutionMatrixHasPThPower.HurwitzDerivation
public import EveryIntegerSubstitutionMatrixHasPThPower.HurwitzLinear
public import Mathlib.Data.Nat.Digits.Defs
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import Mathlib.NumberTheory.Wilson
import Mathlib.Tactic.Ring

set_option autoImplicit false

@[expose] public noncomputable section

namespace EveryIntegerSubstitutionMatrixHasPThPower

namespace Hurwitz

/-- Basis element `ē_i` in the divided-power Hurwitz ring modulo `p`. -/
def basisElem (p i : ℕ) : Hurwitz p :=
  ⟨fun n => if n = i then 1 else 0⟩

theorem basisElem_mul (p i j : ℕ) :
    basisElem p i * basisElem p j = ((i + j).choose i : ZMod p) • basisElem p (i + j) := by
  apply Hurwitz.ext
  funext n
  rw [Algebra.smul_def]
  change hurwitzMul p (basisElem p i).coeff (basisElem p j).coeff n =
    hurwitzMul p (scalar ((i + j).choose i : ZMod p)) (basisElem p (i + j)).coeff n
  rw [scalar_mul_index]
  unfold hurwitzMul basisElem
  dsimp only
  by_cases hn : n = i + j
  · subst hn
    rw [ite_eq_left rfl, mul_one, Finset.sum_eq_single (i, j)]
    · simp
    · intro uv huv hne
      have hsum := Finset.mem_antidiagonal.mp huv
      by_cases hi : uv.1 = i
      · have hj : uv.2 ≠ j := fun h => hne (Prod.ext hi h)
        simp [hi, hj]
      · simp [hi]
    · simp
  · rw [ite_eq_right hn, mul_zero]
    apply Finset.sum_eq_zero
    intro uv huv
    have hsum := Finset.mem_antidiagonal.mp huv
    by_cases hi : uv.1 = i
    · have hj : uv.2 ≠ j := by omega
      simp [hi, hj]
    · simp [hi]

/-- Exact integer multinomial coefficient `(∑ idx)! / ∏ (idx r)!` over a list `l : List ℕ`. -/
def listMultinomial : List ℕ → ℕ
  | [] => 1
  | i :: l => (i + l.sum).choose i * listMultinomial l

theorem listMultinomial_mul_prod_factorial (l : List ℕ) :
    listMultinomial l * (l.map Nat.factorial).prod = l.sum.factorial := by
  induction l with
  | nil => simp [listMultinomial]
  | cons i l ih =>
    simp only [listMultinomial, List.map_cons, List.prod_cons, List.sum_cons]
    calc
      (i + l.sum).choose i * listMultinomial l * (i.factorial * (l.map Nat.factorial).prod)
          = (i + l.sum).choose i * i.factorial *
              (listMultinomial l * (l.map Nat.factorial).prod) := by ring
      _ = (i + l.sum).choose i * i.factorial * l.sum.factorial := by rw [ih]
      _ = (i + l.sum).factorial := by
            simpa [Nat.add_sub_cancel_left] using
              Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right i l.sum)

theorem listMultinomial_pos (l : List ℕ) : 0 < listMultinomial l := by
  have h := listMultinomial_mul_prod_factorial l
  have hpos : 0 < l.sum.factorial := Nat.factorial_pos _
  exact Nat.pos_of_ne_zero (fun hz => by simp [hz] at h; omega)

/-- Product of basis elements equals the multinomial coefficient times the sum basis element. -/
theorem basisElem_list_prod (p : ℕ) (l : List ℕ) :
    (l.map (basisElem p)).prod = (listMultinomial l : ZMod p) • basisElem p l.sum := by
  induction l with
  | nil =>
    simp only [List.map_nil, List.prod_nil, listMultinomial, Nat.cast_one, one_smul, List.sum_nil]
    apply Hurwitz.ext; funext n; rfl
  | cons i l ih =>
    simp only [List.map_cons, List.prod_cons, ih, mul_smul_comm,
      basisElem_mul, smul_smul, listMultinomial, Nat.cast_mul, List.sum_cons, mul_comm]

private theorem list_prod_factorial_ne_zero (xs : List ℕ) :
    (xs.map Nat.factorial).prod ≠ 0 := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    simp only [List.map_cons, List.prod_cons]
    exact mul_ne_zero (Nat.factorial_ne_zero a) ih

/-- Kummer–Legendre valuation identity for multinomial coefficients:
`(p - 1) * ν_p(multinomial l) = ∑_{i ∈ l} s_p(i) - s_p(∑ l)`. -/
theorem sub_one_mul_padicValNat_listMultinomial (p : ℕ) (hp : p.Prime) (l : List ℕ) :
    (p - 1) * padicValNat p (listMultinomial l) + (Nat.digits p l.sum).sum =
      (l.map fun i => (Nat.digits p i).sum).sum := by
  let _ : Fact p.Prime := ⟨hp⟩
  have hprod_ne : (l.map Nat.factorial).prod ≠ 0 := list_prod_factorial_ne_zero l
  have hm_ne : listMultinomial l ≠ 0 := (listMultinomial_pos l).ne'
  have hval_mul : padicValNat p (listMultinomial l * (l.map Nat.factorial).prod) =
      padicValNat p (listMultinomial l) + padicValNat p (l.map Nat.factorial).prod :=
    padicValNat.mul hm_ne hprod_ne
  rw [listMultinomial_mul_prod_factorial] at hval_mul
  have hval_list : ∀ xs : List ℕ,
      (p - 1) * padicValNat p (xs.map Nat.factorial).prod +
        (xs.map fun i => (Nat.digits p i).sum).sum = xs.sum := by
    intro xs
    induction xs with
    | nil => simp
    | cons a xs ih =>
      have hne : (xs.map Nat.factorial).prod ≠ 0 := list_prod_factorial_ne_zero xs
      simp only [List.map_cons, List.prod_cons, List.sum_cons]
      rw [padicValNat.mul (Nat.factorial_ne_zero a) hne, mul_add]
      have ha := sub_one_mul_padicValNat_factorial (p := p) a
      have hle := Nat.digit_sum_le p a
      omega
  have hsum := sub_one_mul_padicValNat_factorial (p := p) l.sum
  have hsum_le := Nat.digit_sum_le p l.sum
  have hl := hval_list l
  have hmul := congrArg ((p - 1) * ·) hval_mul
  rw [mul_add] at hmul
  omega

/-- The multinomial coefficient is divisible by `p` if and only if the base-`p` digit sum
strictly drops (i.e., adding the indices in base `p` produces at least one carry). -/
theorem prime_dvd_listMultinomial_iff_carry (p : ℕ) (hp : p.Prime) (l : List ℕ) :
    p ∣ listMultinomial l ↔
      (Nat.digits p l.sum).sum < (l.map fun i => (Nat.digits p i).sum).sum := by
  let _ : Fact p.Prime := ⟨hp⟩
  have hleg := sub_one_mul_padicValNat_listMultinomial p hp l
  have hm_ne : listMultinomial l ≠ 0 := (listMultinomial_pos l).ne'
  have hp1 : 0 < p - 1 := by have := hp.two_le; omega
  constructor
  · intro hdvd
    have hpos : 0 < padicValNat p (listMultinomial l) :=
      one_le_padicValNat_of_dvd hm_ne hdvd
    have : 0 < (p - 1) * padicValNat p (listMultinomial l) := Nat.mul_pos hp1 hpos
    omega
  · intro hlt
    have hpos : 0 < padicValNat p (listMultinomial l) := by
      by_contra h0
      push Not at h0
      have hz : padicValNat p (listMultinomial l) = 0 := Nat.eq_zero_of_le_zero h0
      rw [hz, mul_zero, zero_add] at hleg
      omega
    exact dvd_of_one_le_padicValNat hpos

/-- **Lemma 9 (Carries and degree gain, all primes `p` including `p = 2`).**
In `Hurwitz p`:
(1) basis products equal the multinomial coefficient times the sum basis element, and
    `p` divides the multinomial iff base-`p` addition has a carry (digit-sum drop);
(2) `u ^ p = 0` for every `u` of order at least `1`;
(3) for every `v` of order at least `2`, `H := ((p - 1)! : ZMod p)⁻¹ • (v * ∂^(p-1)(v^(p-1)))`
    satisfies `(v • ∂)^[p] f = H * ∂ f` and has order at least `d = C(p,2) + 2`. -/
theorem hurwitz_carry_all_parts (p : ℕ) (hp : p.Prime) :
    (∀ l : List ℕ, (l.map (basisElem p)).prod = (listMultinomial l : ZMod p) • basisElem p l.sum ∧
      (p ∣ listMultinomial l ↔
        (Nat.digits p l.sum).sum < (l.map fun i => (Nat.digits p i).sum).sum)) ∧
    (∀ u : Hurwitz p, u.coeff 0 = 0 → u ^ p = 0) ∧
    (∀ v : Hurwitz p, v.coeff 0 = 0 → v.coeff 1 = 0 →
      let H : Hurwitz p :=
        (((p - 1).factorial : ZMod p)⁻¹) • (v * (derivative^[p - 1] (v ^ (p - 1))))
      (∀ f : Hurwitz p, (v • derivative : Derivation ℤ _ _)^[p] f = H * derivative f) ∧
      (∀ i < p.choose 2 + 2, H.coeff i = 0)) := by
  let _ : Fact p.Prime := ⟨hp⟩
  refine ⟨fun l => ⟨basisElem_list_prod p l, prime_dvd_listMultinomial_iff_carry p hp l⟩,
    fun u hu => pow_prime_eq_zero u hu hp, ?_⟩
  intro v v₀ v₁
  dsimp only
  have hwilson : (((p - 1).factorial : ZMod p)⁻¹) • (v * (derivative^[p - 1] (v ^ (p - 1)))) =
      -(v * (derivative^[p - 1] (v ^ (p - 1)))) := by
    rw [ZMod.wilsons_lemma p, inv_neg, inv_one, neg_smul, one_smul]
  rw [hwilson]
  constructor
  · intro f
    obtain ⟨x, hx⟩ := derivative_surjective (p := p) 1
    rw [restricted_derivation derivative v x hx p hp f,
      restricted_derivation_coefficient derivative derivative_surjective v p hp,
      pow_prime_eq_zero v v₀ hp, zero_mul, zero_add]
  · intro i hi
    change -(hurwitzMul p v.coeff (derivative^[p - 1] (v ^ (p - 1))).coeff i) = 0
    rw [neg_eq_zero]
    rcases hp.eq_two_or_odd' with rfl | ⟨h, hph⟩
    · have hi3 : i < 3 := by simpa using hi
      have hE : (derivative^[1] (v ^ 1)).coeff = fun j => v.coeff (j + 1) := by
        funext j
        rw [pow_one, derivative_iter_coeff]
      rw [show (2 - 1 : ℕ) = 1 from rfl, hE]
      apply Finset.sum_eq_zero
      intro uv huv
      have hsum := Finset.mem_antidiagonal.mp huv
      rcases (by omega : uv.1 = 0 ∨ uv.1 = 1 ∨ (uv.1 = 2 ∧ uv.2 = 0)) with h0 | h1 | ⟨_, h2⟩
      · rw [h0, v₀, mul_zero, zero_mul]
      · rw [h1, v₁, mul_zero, zero_mul]
      · rw [h2]; simp [v₁]
    · have hi' : i < h * p + 2 := by rw [← odd_corner_index p h hph]; exact hi
      have hE : (derivative^[p - 1] (v ^ (p - 1))).coeff =
          fun j => hurwitzPow p v.coeff (p - 1) (j + (p - 1)) := by
        funext j
        rw [derivative_iter_coeff, pow_coeff]
      rw [hE]
      exact hurwitz_differential_product_order p h hp hph v.coeff v₀ v₁ i hi'

end Hurwitz

end EveryIntegerSubstitutionMatrixHasPThPower
