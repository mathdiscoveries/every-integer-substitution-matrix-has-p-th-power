/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.RingTheory.Derivation.Basic
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Data.Nat.Choose.Dvd
public import Mathlib.Algebra.CharP.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

set_option autoImplicit false

@[expose] public section

namespace EveryIntegerSubstitutionMatrixHasPThPower

variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]

private theorem iterate_product (D : Derivation R A A) (T : A →+ A)
    (rule : ∀ f g, T (f*g) = D f * g + f * T g) (n : ℕ) (f g : A) :
    T^[n] (f*g) = ∑ ij ∈ Finset.antidiagonal n,
      (n.choose ij.1 : A) * (D^[ij.1] f * T^[ij.2] g) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, map_sum,
      Finset.sum_antidiagonal_choose_succ_mul (fun i j => D^[i] f * T^[j] g),
      ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro ij hij
    have hs := Finset.mem_antidiagonal.mp hij
    have symm : n.choose ij.2 = n.choose ij.1 := by
      rw [← Nat.choose_symm (show ij.1 ≤ n by omega)]
      congr 1
      omega
    rw [← nsmul_eq_mul, map_nsmul, nsmul_eq_mul, rule, symm]
    simp only [Function.iterate_succ_apply']
    ring

/-- In the prime iterate of a twisted product rule, all interior binomial
coefficients vanish. This also works when A has nilpotents. -/
theorem iterate_prime_product (D : Derivation R A A) (T : A →+ A)
    (rule : ∀ f g, T (f*g) = D f * g + f * T g) (p : ℕ) (hp : p.Prime) [CharP A p]
    (f g : A) : T^[p] (f*g) = D^[p] f * g + f * T^[p] g := by
  rw [iterate_product D T rule]
  let term (ij : ℕ × ℕ) : A := (p.choose ij.1 : A) * (D^[ij.1] f * T^[ij.2] g)
  change (∑ ij ∈ Finset.antidiagonal p, term ij) = _
  calc
    _ = ∑ ij ∈ ({(0,p),(p,0)} : Finset (ℕ × ℕ)), term ij := by
      symm
      apply Finset.sum_subset
      · intro ij hij
        rcases Finset.mem_insert.mp hij with he | he
        · rw [he]; simp
        · rw [Finset.mem_singleton.mp he]; simp
      · intro ij h hnot
        have hs := Finset.mem_antidiagonal.mp h
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
        have hp0 : ij.1 ≠ 0 := fun e => hnot.1 (Prod.ext e (by omega))
        have hlt : ij.1 < p := by
          by_contra! he
          exact hnot.2 (Prod.ext (by omega) (by omega))
        have hz := (CharP.cast_eq_zero_iff A p (p.choose ij.1)).2 (hp.dvd_choose_self hp0 hlt)
        simp [term, hz]
    _ = _ := by simp [term, hp.ne_zero, Ne.symm hp.ne_zero, add_comm]

/-- For a quadratic vector field D x = u*x²+v with constant u and v, its
p-th iterate on x is (-u*v)^h times D x when p = 2h+1. No inverse or
division is used, so this applies in truncated characteristic-p rings. -/
theorem quadratic_derivation_iterate (p h : ℕ) (hp : p.Prime) (ph : p = 2*h+1)
    [CharP A p] (D : Derivation R A A) (u v x : A) (du : D u = 0) (dv : D v = 0)
    (dx : D x = u*x^2+v) : D^[p] x = (-u*v)^h * (u*x^2+v) := by
  let T : A →+ A := {
    toFun := fun f => D f - u*x*f
    map_zero' := by simp
    map_add' := fun f g => by simp only [map_add, mul_add]; ring }
  have rule (f g : A) : T (f*g) = D f * g + f * T g := by
    change D (f*g) - _ = _ + f * (D g - _)
    rw [D.leibniz]
    simp only [smul_eq_mul]
    ring
  have constant (c : A) (hc : D c = 0) (f : A) : T (c*f) = c * T f := by
    rw [rule, hc, zero_mul, zero_add]
  let c := -u*v
  have dc : D c = 0 := by simp [c, D.leibniz, du, dv]
  have tx : T x = v := by change D x - _ = v; rw [dx]; ring
  have t1 : T 1 = -u*x := by simp [T]
  have tx2 : T (T x) = c*x := by rw [tx]; change D v - _ = _; rw [dv]; dsimp [c]; ring
  have t12 : T (T 1) = c*1 := by
    rw [t1, constant (-u) (by simp [du]), tx]; simp [c]
  have even (n : ℕ) (f : A) (step : T (T f) = c*f) : T^[2*n] f = c^n * f := by
    induction n with
    | zero => simp
    | succ n ih =>
      have hc : D (c^n) = 0 := by rw [D.leibniz_pow, dc]; simp
      rw [show 2*(n+1) = (2*n+1)+1 by omega, Function.iterate_succ_apply',
        Function.iterate_succ_apply', ih, constant _ hc, constant _ hc, step, pow_succ]
      ring
  have result := iterate_prime_product D T rule p hp x 1
  have power (f : A) (step : T (T f) = c*f) : T^[p] f = c^h * T f := by
    rw [ph, Function.iterate_succ_apply', even h f step]
    apply constant
    rw [D.leibniz_pow, dc]
    simp
  rw [mul_one, mul_one, power x tx2, power 1 t12, tx, t1] at result
  change D^[p] x = c^h * _
  linear_combination -result

/-- For the two weighted generators, the p-th iterate has precisely the two
displayed terms before any additional relations in the coefficient ring. -/
theorem quadratic_derivation_graded (p h : ℕ) (hp : p.Prime) (ph : p = 2*h+1)
    [CharP A p] (D : Derivation R A A) (u v x y : A)
    (du : D u = 0) (dv : D v = 0) (dy : D y = 0) (dx : D x = u*x^2+v*y) :
    D^[p] x = (-u*v)^h * (u*x^2*y^h + v*y^(h+1)) := by
  rw [quadratic_derivation_iterate p h hp ph D u (v*y) x du (by simp [D.leibniz, dv, dy]) dx,
    show -u*(v*y) = (-u*v)*y by ring, mul_pow, pow_succ]
  ring

/-- A one-step agreement of two additive maps on leading terms propagates
through iteration. F n denotes the terms of weight at least n. -/
theorem iterate_agree_mod_weight {B : Type*} [AddCommGroup B] (F : ℕ → AddSubgroup B)
    (δ E : B →+ B)
    (raisesδ : ∀ n b, b ∈ F n → δ b ∈ F (n+1))
    (raisesE : ∀ n b, b ∈ F n → E b ∈ F (n+1))
    (agree : ∀ n b, b ∈ F n → δ b - E b ∈ F (n+2))
    (w k : ℕ) (b : B) (hb : b ∈ F w) :
    δ^[k] b - E^[k] b ∈ F (w+k+1) := by
  have step (j : ℕ) : E^[j] b ∈ F (w+j) ∧ δ^[j] b - E^[j] b ∈ F (w+j+1) := by
    induction j with
    | zero => simpa using And.intro hb ((F (w+1)).zero_mem)
    | succ j ih =>
      constructor
      · simpa only [Function.iterate_succ_apply', Nat.add_assoc] using raisesE _ _ ih.1
      · have err := (F (w+j+2)).add_mem (raisesδ _ _ ih.2) (agree _ _ ih.1)
        rw [map_sub, sub_add_sub_cancel] at err
        simpa only [Function.iterate_succ_apply', Nat.add_assoc] using err
  exact (step k).2

/-- The leading two terms of the p-th displacement, provided the one-step
weight comparison has been established for the actual substitution. -/
theorem quadratic_displacement_mod_weight (p h : ℕ) (hp : p.Prime) (ph : p = 2*h+1)
    [CharP A p] (D : Derivation R A A) (u v x y : A)
    (du : D u = 0) (dv : D v = 0) (dy : D y = 0) (dx : D x = u*x^2+v*y)
    (F : ℕ → AddSubgroup A) (δ : A →+ A) (hx : x ∈ F 1)
    (raisesδ : ∀ n b, b ∈ F n → δ b ∈ F (n+1))
    (raisesD : ∀ n b, b ∈ F n → D b ∈ F (n+1))
    (agree : ∀ n b, b ∈ F n → δ b - D b ∈ F (n+2)) :
    δ^[p] x - (-u*v)^h * (u*x^2*y^h + v*y^(h+1)) ∈ F (p+2) := by
  have e := iterate_agree_mod_weight F δ D.toLinearMap.toAddMonoidHom raisesδ raisesD agree 1 p x hx
  change δ^[p] x - D^[p] x ∈ F (1+p+1) at e
  rw [quadratic_derivation_graded p h hp ph D u v x y du dv dy dx] at e
  simpa only [show 1+p+1 = p+2 by omega] using e

end EveryIntegerSubstitutionMatrixHasPThPower
