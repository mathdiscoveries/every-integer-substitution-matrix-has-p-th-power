/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import EveryIntegerSubstitutionMatrixHasPThPower.RestrictedDerivation
public import Mathlib.RingTheory.Derivation.MapCoeffs
public import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

set_option autoImplicit false

@[expose] public noncomputable section

namespace EveryIntegerSubstitutionMatrixHasPThPower

open Polynomial
open scoped Polynomial nonZeroDivisors

variable {A : Type*} [CommRing A]

/-- Integrating v^(p−1) determines the coefficient of the first derivative
in the restricted power whenever v^(p−1) can be cancelled. -/
private theorem coefficient_regular (d : Derivation ℤ A A) (v x s : A)
    (dx : d x = 1) (p : ℕ) (hp : p.Prime) [CharP A p] [Algebra (ZMod p) A]
    (ds : d s = v^(p-1)) (regular : v^(p-1) ∈ A⁰) :
    (v • d : Derivation ℤ A A)^[p-1] v = -(v * d^[p-1] (v^(p-1))) := by
  let D : Derivation ℤ A A := v • d
  have split : p-1+1=p := by have := hp.pos; omega
  have vp : v*v^(p-1)=v^p := by rw [← pow_succ', split]
  have step : D s = v^p := by change v*d s = _; rw [ds, vp]
  have flat : D (v^p) = 0 := by
    simp [D, Derivation.leibniz_pow, smul_eq_mul, nsmul_eq_mul]
  obtain ⟨k, hk⟩ : ∃ k, p=(k+1)+1 := ⟨p-2, by have := hp.two_le; omega⟩
  have vanish : D^[p] s = 0 := by
    rw [hk, Function.iterate_succ_apply, step, Function.iterate_succ_apply, flat]
    exact Function.iterate_fixed D.map_zero k
  have power := restricted_derivation d v x dx p hp s
  change D^[p] s = v^p * d^[p] s + D^[p-1] v * d s at power
  have deriv : d^[p] s = d^[p-1] (v^(p-1)) := by
    conv_lhs => rw [← split, Function.iterate_succ_apply, ds]
  rw [vanish, deriv, ds, ← vp] at power
  apply eq_neg_of_add_eq_zero_left
  apply (mem_nonZeroDivisors_iff_right.mp regular)
  linear_combination -power

/-- For a surjective derivation the first-order coefficient formula also
holds at zero divisors. Adjoining a constant indeterminate makes X+v monic.
The identity specializes at X=0 after cancellation in the polynomial ring. -/
theorem restricted_derivation_coefficient (d : Derivation ℤ A A)
    (surj : Function.Surjective d) (v : A) (p : ℕ) (hp : p.Prime)
    [CharP A p] [Algebra (ZMod p) A] :
    (v • d : Derivation ℤ A A)^[p-1] v = -(v * d^[p-1] (v^(p-1))) := by
  let _ : Differential A := ⟨d⟩
  let L : Derivation ℤ A[X] A[X] := Differential.mapCoeffs
  let V : A[X] := X + C v
  have lift (f : A[X]) : ∃ g, L g = f := by
    induction f using Polynomial.induction_on' with
    | add a b ha hb =>
      obtain ⟨a',rfl⟩ := ha
      obtain ⟨b',rfl⟩ := hb
      exact ⟨a'+b',map_add L _ _⟩
    | monomial i c =>
      obtain ⟨u,hu⟩ := surj c
      refine ⟨monomial i u, ?_⟩
      rw [show L (monomial i u) = monomial i (d u) from Differential.mapCoeffs_monomial i u, hu]
  obtain ⟨x,dx⟩ := lift 1
  obtain ⟨s,ds⟩ := lift (V^(p-1))
  have regular : V^(p-1) ∈ (A[X])⁰ := ((monic_X_add_C v).pow (p-1)).mem_nonZeroDivisors
  have eqn := coefficient_regular L V x s dx p hp ds regular
  let ev : A[X] →+* A := Polynomial.constantCoeff
  have evV : ev V = v := by simp [ev,V]
  have evL (g : A[X]) : ev (L g) = d (ev g) := rfl
  have evI (S : A[X] → A[X]) (T : A → A) (agree : ∀ g, ev (S g)=T (ev g))
      (n : ℕ) (g : A[X]) : ev (S^[n] g) = T^[n] (ev g) := by
    induction n with
    | zero => rfl
    | succ n ih => simp only [Function.iterate_succ_apply', agree, ih]
  have weighted (g : A[X]) : ev ((V • L : Derivation ℤ A[X] A[X]) g) =
      (v • d : Derivation ℤ A A) (ev g) := by
    simp only [Derivation.smul_apply, smul_eq_mul, map_mul, evV, evL]
  have first := evI (V • L : Derivation ℤ A[X] A[X]) (v • d : Derivation ℤ A A) weighted (p-1) V
  have last := evI L d evL (p-1) (V^(p-1))
  rw [evV] at first
  rw [map_pow, evV] at last
  refine first.symm.trans ((congrArg ev eqn).trans ?_)
  rw [map_neg, map_mul, evV]
  exact congrArg (fun z : A => -(v*z)) last

end EveryIntegerSubstitutionMatrixHasPThPower
