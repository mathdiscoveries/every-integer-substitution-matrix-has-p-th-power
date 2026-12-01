/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import EveryIntegerSubstitutionMatrixHasPThPower.QuadraticDerivation
public import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

set_option autoImplicit false

@[expose] public section

namespace EveryIntegerSubstitutionMatrixHasPThPower

variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]

private theorem normal_expansion (d : Derivation R A A) (v : A) (n : ℕ) :
    ∃ c : ℕ → A, ∀ f : A, (v • d : Derivation R A A)^[n] f =
      (∑ k ∈ Finset.range n, c k * d^[k] f) + v^n * d^[n] f := by
  induction n with
  | zero => exact ⟨0, by simp⟩
  | succ n ih =>
    obtain ⟨c, h⟩ := ih
    let a (k : ℕ) := if k = n then v^n else c k
    have expand (f : A) : (v • d : Derivation R A A)^[n] f =
        ∑ k ∈ Finset.range (n+1), a k * d^[k] f := by
      rw [h, Finset.sum_range_succ]
      simp only [a, ite_true, eq_self]
      congr 1
      apply Finset.sum_congr rfl
      intro k hk
      simp [Nat.ne_of_lt (Finset.mem_range.mp hk)]
    let b : ℕ → A := fun k => v * d (a k) + (if k=0 then 0 else v * a (k-1))
    refine ⟨b, fun f => ?_⟩
    rw [Function.iterate_succ_apply', expand f, Derivation.smul_apply, smul_eq_mul, map_sum,
      Finset.mul_sum]
    have terms (k : ℕ) : v * d (a k * d^[k] f) =
        (v * d (a k)) * d^[k] f + (v * a k) * d^[k+1] f := by
      simp only [Derivation.leibniz, smul_eq_mul, Function.iterate_succ_apply']
      ring
    simp only [terms, Finset.sum_add_distrib, b, add_mul]
    rw [add_assoc]
    congr 1
    rw [Finset.sum_range_succ, Finset.sum_range_succ' (f := fun k =>
      (if k = 0 then (0:A) else v*a (k-1)) * d^[k] f)]
    simp [a, pow_succ']

private theorem iter_zero (d : Derivation R A A) (n : ℕ) : d^[n] 0 = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [Function.iterate_succ_apply', ih]

private theorem iter_one (d : Derivation R A A) (n : ℕ) : d^[n+1] 1 = 0 := by
  rw [Function.iterate_succ_apply, Derivation.map_one_eq_zero, iter_zero]

private theorem iter_monomial (d : Derivation R A A) (x : A) (dx : d x = 1) (m k : ℕ) :
    d^[k] (x^m) = (m.descFactorial k : A) * x^(m-k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, Derivation.leibniz, Derivation.leibniz_pow,
      Derivation.map_natCast, dx, Nat.descFactorial_succ]
    simp only [smul_eq_mul, mul_one, mul_zero, add_zero, nsmul_eq_mul, Nat.cast_mul]
    rw [show m-(k+1)=m-k-1 by omega]
    ring

/-- In characteristic p the p-th iterate of v times a derivation has only two
differential terms. A coordinate with derivative one suffices even when the
coefficient algebra contains nilpotents. -/
theorem restricted_derivation (d : Derivation R A A) (v x : A) (dx : d x = 1)
    (p : ℕ) (hp : p.Prime) [CharP A p] [Algebra (ZMod p) A] (f : A) :
    (v • d : Derivation R A A)^[p] f = v^p * d^[p] f +
      (v • d : Derivation R A A)^[p-1] v * d f := by
  let D : Derivation R A A := v • d
  let w := D^[p-1] v
  let F (g : A) := D^[p] g - v^p * d^[p] g - w * d g
  have rule (L : Derivation R A A) (g h : A) :
      L^[p] (g*h) = L^[p] g*h + g*L^[p] h := by
    exact iterate_prime_product L L.toLinearMap.toAddMonoidHom
      (fun a b => by simp [Derivation.leibniz, smul_eq_mul, add_comm, mul_comm]) p hp g h
  have prod (g h : A) : F (g*h) = F g*h + g*F h := by
    simp only [F, rule, Derivation.leibniz, smul_eq_mul]
    ring
  have hx (L : Derivation R A A) (g : A) : L^[p] g = L^[p-1] (L g) := by
    conv_lhs => rw [show p=(p-1)+1 by have := hp.pos; omega, Function.iterate_succ_apply]
  obtain ⟨m, hm⟩ : ∃ m, p-1=m+1 := ⟨p-2, by have := hp.two_le; omega⟩
  have Fx : F x = 0 := by
    simp only [F, hx D x, hx d x, D, Derivation.smul_apply, smul_eq_mul, dx, mul_one]
    simp [w, D, hm, iter_one]
  have Fpow (k : ℕ) : F (x^k) = 0 := by
    induction k with
    | zero => simp [F, hx D 1, hx d 1]
    | succ k ih => simp [pow_succ, prod, ih, Fx]
  obtain ⟨c, hc⟩ := normal_expansion d v p
  let b (k : ℕ) := c k - if k=1 then w else 0
  have expand (g : A) : F g = ∑ k ∈ Finset.range p, b k * d^[k] g := by
    simp only [F, D, hc, b, sub_mul, Finset.sum_sub_distrib, ite_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_range, hp.one_lt, ite_true, Function.iterate_one]
    ring
  have zero (k : ℕ) (hk : k<p) : b k = 0 := by
    induction k using Nat.strong_induction_on with
    | h k ih =>
      have hz := Fpow k
      rw [expand, Finset.sum_eq_single k, iter_monomial d x dx, Nat.descFactorial_self,
        Nat.sub_self, pow_zero, mul_one] at hz
      · let _ : Fact p.Prime := ⟨hp⟩
        have nonzero : (k.factorial : ZMod p) ≠ 0 := by
          rw [Ne, ZMod.natCast_eq_zero_iff]
          exact fun he => (hp.dvd_factorial.mp he).not_gt hk
        have unit : IsUnit (k.factorial : A) := by
          simpa using (isUnit_iff_ne_zero.mpr nonzero).map (algebraMap (ZMod p) A)
        exact (unit.mul_left_inj.mp (hz.trans (zero_mul _).symm))
      · intro j hj hne
        rcases lt_or_gt_of_ne hne with smaller | larger
        · simp [ih _ smaller (smaller.trans hk)]
        · simp [iter_monomial d x dx, Nat.descFactorial_eq_zero_iff_lt.mpr larger]
      · simp [Finset.mem_range.mpr hk]
  have hz : F f = 0 := by
    rw [expand]
    exact Finset.sum_eq_zero fun k hk => by rw [zero k (Finset.mem_range.mp hk), zero_mul]
  change D^[p] f = v^p * d^[p] f + w*d f
  change D^[p] f - _ - _ = 0 at hz
  linear_combination hz

end EveryIntegerSubstitutionMatrixHasPThPower
