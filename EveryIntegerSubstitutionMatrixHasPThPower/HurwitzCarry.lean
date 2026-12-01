/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import EveryIntegerSubstitutionMatrixHasPThPower.HurwitzWeight

set_option autoImplicit false

@[expose] public section

namespace EveryIntegerSubstitutionMatrixHasPThPower

/-- Product in the divided-power basis over the prime field. Every output
coefficient is a finite sum, with no truncation of either input. -/
def hurwitzMul (p : ℕ) (f g : ℕ → ZMod p) (i : ℕ) : ZMod p :=
  ∑ uv ∈ Finset.antidiagonal i, (i.choose uv.1 : ZMod p) * f uv.1 * g uv.2

def hurwitzPow (p : ℕ) (f : ℕ → ZMod p) : ℕ → ℕ → ZMod p
  | 0 => fun i => if i=0 then 1 else 0
  | k+1 => hurwitzMul p f (hurwitzPow p f k)

/-- On every surviving term the base-p units add without a carry. Thus
lower bounds for the weights of two factors add under multiplication. -/
theorem hurwitzMul_weight (p : ℕ) (hp : p.Prime) (f g : ℕ → ZMod p) (l m : ℕ)
    (hf : ∀ i, hurwitzWeight p i < l → f i = 0)
    (hg : ∀ i, hurwitzWeight p i < m → g i = 0) (i : ℕ)
    (hi : hurwitzWeight p i < l+m) : hurwitzMul p f g i = 0 := by
  apply Finset.sum_eq_zero
  intro uv huv
  have e := Finset.mem_antidiagonal.mp huv
  by_cases vanish : (i.choose uv.1 : ZMod p) = 0
  · simp [vanish]
  have add := weight_of_binom_ne_zero p uv.1 uv.2 hp (by rwa [e])
  rw [e] at add
  by_cases low : hurwitzWeight p uv.1 < l
  · rw [hf _ low, mul_zero, zero_mul]
  · rw [hg _ (by omega), mul_zero]

/-- The k-th divided-power-basis product of a series of order at least two
has weight at least 2k. -/
theorem hurwitzPow_weight (p : ℕ) (hp : p.Prime) (v : ℕ → ZMod p) (v₀ : v 0=0) (v₁ : v 1=0)
    (k i : ℕ) (low : hurwitzWeight p i < 2*k) : hurwitzPow p v k i = 0 := by
  have first (b : ℕ) (h : hurwitzWeight p b < 2) : v b = 0 := by
    dsimp [hurwitzWeight] at h
    have q : b/p = 0 := by omega
    have sm := (Nat.div_eq_zero_iff_lt hp.pos).1 q
    rw [Nat.mod_eq_of_lt sm,q] at h
    rcases (by omega : b=0 ∨ b=1) with rfl | rfl <;> assumption
  induction k generalizing i with
  | zero => omega
  | succ k ih =>
    exact hurwitzMul_weight p hp v (hurwitzPow p v k) 2 (2*k) first ih i (by omega)

/-- For p=2h+1 a nonzero coefficient of v^(p−1) must occur at or above
hp+2h. This is the units-carry estimate for the general column tail. -/
theorem hurwitzPow_pred_order (p h : ℕ) (hp : p.Prime) (ph : p=2*h+1)
    (v : ℕ → ZMod p) (v₀ : v 0=0) (v₁ : v 1=0) (i : ℕ) (hi : i < h*p+2*h) :
    hurwitzPow p v (p-1) i = 0 := by
  apply hurwitzPow_weight p hp v v₀ v₁
  let r := i%p
  let t := i/p
  have hr : r<p := Nat.mod_lt _ hp.pos
  have digits : p*t+r = i := Nat.div_add_mod i p
  change r+2*t < 2*(p-1)
  by_cases le : t≤h
  · by_cases eq : t=h
    · rw [eq] at digits ⊢
      rw [Nat.mul_comm p h] at digits
      omega
    · omega
  · have mul := Nat.mul_le_mul_left p (by omega : h+1 ≤ t)
    rw [Nat.mul_succ, Nat.mul_comm p h] at mul
    omega

/-- Multiplying the (p−1)-st derivative of v^(p−1) by v shifts the
first possible row to the exact conjectured corner hp+2. -/
theorem hurwitz_differential_product_order (p h : ℕ) (hp : p.Prime) (ph : p=2*h+1)
    (v : ℕ → ZMod p) (v₀ : v 0=0) (v₁ : v 1=0) (i : ℕ) (hi : i<h*p+2) :
    hurwitzMul p v (fun j => hurwitzPow p v (p-1) (j+(p-1))) i = 0 := by
  apply Finset.sum_eq_zero
  intro uv huv
  have e := Finset.mem_antidiagonal.mp huv
  rcases lt_or_ge uv.1 2 with small | large
  · rcases (by omega : uv.1=0 ∨ uv.1=1) with zero | one
    · rw [zero,v₀,mul_zero,zero_mul]
    · rw [one,v₁,mul_zero,zero_mul]
  · change _ * hurwitzPow p v (p-1) (uv.2+(p-1)) = 0
    rw [hurwitzPow_pred_order p h hp ph v v₀ v₁ (uv.2+(p-1)) (by omega), mul_zero]

end EveryIntegerSubstitutionMatrixHasPThPower
