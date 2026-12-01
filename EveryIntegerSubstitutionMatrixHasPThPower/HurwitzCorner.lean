/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import EveryIntegerSubstitutionMatrixHasPThPower.HurwitzLinear
public import EveryIntegerSubstitutionMatrixHasPThPower.QuadraticDerivation
public import Mathlib.Algebra.Polynomial.Derivation
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

set_option autoImplicit false

@[expose] public noncomputable section

namespace EveryIntegerSubstitutionMatrixHasPThPower

open Polynomial

/-- Read the two digits of a row, including the cases where either is zero. -/
theorem hurwitzWeight_digits (p t r : ℕ) (hp : 0 < p) (hr : r < p) :
    hurwitzWeight p (t*p+r) = r+2*t := by
  rw [Nat.mul_comm t p]
  simp [hurwitzWeight, Nat.mul_add_div hp, Nat.mod_eq_of_lt hr, Nat.div_eq_of_lt hr]

private theorem choose_digits (p t r k : ℕ) (hp : p.Prime) (hr : r < p) (hk : k < p) :
    ((t*p+r).choose k : ZMod p) = (r.choose k : ZMod p) := by
  let _ : Fact p.Prime := ⟨hp⟩
  rw [Nat.mul_comm t p]
  apply (ZMod.natCast_eq_natCast_iff _ _ _).2
  simpa [Nat.mul_add_div hp.pos, Nat.mod_eq_of_lt hr, Nat.mod_eq_of_lt hk, Nat.div_eq_of_lt hk]
    using Choose.choose_modEq_choose_mod_mul_choose_div_nat (p := p) (n := p*t+r) (k := k)

private theorem choose_prime_digit (p t r : ℕ) (hp : p.Prime) (hr : r < p) :
    ((t*p+r).choose p : ZMod p) = (t : ZMod p) := by
  let _ : Fact p.Prime := ⟨hp⟩
  rw [Nat.mul_comm t p]
  apply (ZMod.natCast_eq_natCast_iff _ _ _).2
  simpa [Nat.mul_add_div hp.pos, Nat.div_self hp.pos, Nat.div_eq_of_lt hr]
    using Choose.choose_modEq_choose_mod_mul_choose_div_nat (p := p) (n := p*t+r) (k := p)

/-- In row tp+r the two possible predecessors have digits (t,r-1)
and (t-1,r+1). At either digit boundary the absent contribution is zero. -/
theorem hurwitzLeading_row (p n t r : ℕ) (hp : p.Prime) (odd : 2 < p) (hr : r < p)
    (hi : t*p+r < n) (x y : ZMod p) (j : Fin n) :
    hurwitzLeading p n x y ⟨t*p+r,hi⟩ j =
      (if 2 ≤ r ∧ j.val+1 = t*p+r then (r.choose 2 : ZMod p)*x else 0) +
      (if 0<t ∧ r+1<p ∧ j.val+(p-1)=t*p+r then (t : ZMod p)*y else 0) := by
  have w := hurwitzWeight_digits p t r hp.pos hr
  have dt : 0<t → (t-1)*p+p=t*p := by
    intro h
    rw [← Nat.succ_mul, show (t-1).succ = t by omega]
  dsimp [hurwitzLeading]
  by_cases first : t*p+r=j.val+1
  · have notSecond : j.val+(p-1) ≠ t*p+r := by omega
    rw [ite_eq_right (show ¬ (0<t ∧ r+1<p ∧ j.val+(p-1)=t*p+r) by tauto), add_zero]
    by_cases pos : 0<j.val
    · have symm : (t*p+r).choose (j.val-1) = (t*p+r).choose 2 :=
        Nat.choose_symm_of_eq_add (by omega)
      have val := choose_digits p t r 2 hp hr odd
      by_cases rem : r = 0
      · have ht : 0<t := by
          refine Nat.pos_of_ne_zero (fun z => ?_)
          simp [z,rem] at first
        have eq : j.val=(t-1)*p+(p-1) := by have := dt ht; omega
        have wj := hurwitzWeight_digits p (t-1) (p-1) hp.pos (by omega)
        have no : hurwitzWeight p (t*p+r) ≠ hurwitzWeight p j.val+1 := by rw [w,eq,wj]; omega
        rw [ite_eq_right (fun h => no h.2)]
        simp [rem]
      · have eq : j.val=t*p+(r-1) := by omega
        have wj := hurwitzWeight_digits p t (r-1) hp.pos (by omega)
        have yes : hurwitzWeight p (t*p+r) = hurwitzWeight p j.val+1 := by rw [w,eq,wj]; omega
        rw [ite_eq_left ⟨pos,yes⟩, ite_eq_left first, symm, val]
        by_cases ge : 2 ≤ r
        · rw [ite_eq_left ⟨ge,first.symm⟩]
        · simp [ge,Nat.choose_eq_zero_of_lt (by omega : r < 2)]
    · have small : r < 2 := by omega
      simp [pos, Nat.not_le.mpr small]
  · by_cases second : t*p+r=j.val+(p-1)
    · rw [ite_eq_right (show ¬ (2 ≤ r ∧ j.val+1=t*p+r) by tauto), zero_add]
      by_cases edge : r+1=p
      · have eq : j.val=t*p+0 := by omega
        have wj := hurwitzWeight_digits p t 0 hp.pos hp.pos
        have no : hurwitzWeight p (t*p+r) ≠ hurwitzWeight p j.val+1 := by rw [w,eq,wj]; omega
        simp [no,edge]
      · by_cases ht : 0<t
        · have eq : j.val=(t-1)*p+(r+1) := by have := dt ht; omega
          have wj := hurwitzWeight_digits p (t-1) (r+1) hp.pos (by omega)
          have yes : hurwitzWeight p (t*p+r) = hurwitzWeight p j.val+1 := by rw [w,eq,wj]; omega
          have pos : 0<j.val := by omega
          have symm : (t*p+r).choose (j.val-1) = (t*p+r).choose p :=
            Nat.choose_symm_of_eq_add (by omega)
          rw [ite_eq_left ⟨pos,yes⟩, ite_eq_right first, ite_eq_left second, symm,
            choose_prime_digit p t r hp hr, ite_eq_left ⟨ht,by omega,second.symm⟩]
        · have z : t=0 := by omega
          simp [z] at second
          omega
    · simp [first,second,Ne.symm first,Ne.symm second]

/-- Polynomial form of the degree-one displacement after suppressing the
homogeneous Y-coordinate. The weight recovers its exponent from the X-degree. -/
def bellQuadratic {p : ℕ} (u v : ZMod p) : Derivation (ZMod p) (Polynomial (ZMod p)) (Polynomial (ZMod p)) :=
  Polynomial.mkDerivation (ZMod p) (C u * X^2 + C v)

/-- The two digit factorials convert polynomial coefficients to the
divided-power basis of the frozen matrix. -/
def digitCoeff {p : ℕ} (f : Polynomial (ZMod p)) (t r : ℕ) : ZMod p :=
  (r.factorial : ZMod p) * t.factorial * f.coeff r

private theorem degree_iterate {p : ℕ} (hp : p.Prime) (u v : ZMod p) (k : ℕ) :
    ((bellQuadratic u v)^[k] X).natDegree ≤ k+1 := by
  let _ : Fact p.Prime := ⟨hp⟩
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    let f := (bellQuadratic u v)^[k] X
    change ((bellQuadratic u v) f).natDegree ≤ _
    rw [bellQuadratic, Polynomial.mkDerivation_apply, smul_eq_mul]
    have dg : (C u * X^2 + C v).natDegree ≤ 2 :=
      (natDegree_add_le _ _).trans (max_le
        ((natDegree_mul_le ..).trans (by simp)) (by simp))
    have df := natDegree_derivative_le f
    change f.natDegree ≤ k+1 at ih
    exact (natDegree_mul_le ..).trans (by omega)

private theorem digitCoeff_step {p : ℕ} (hp : p.Prime)
    (u v : ZMod p) (k t r : ℕ) (hr : r < p) (weight : r+2*t=k+2) :
    let f := (bellQuadratic u v)^[k] X
    digitCoeff (bellQuadratic u v f) t r =
      (if 2 ≤ r then (r.choose 2 : ZMod p)*(2*u)*digitCoeff f t (r-1) else 0) +
      (if 0<t ∧ r+1<p then (t : ZMod p)*v*digitCoeff f (t-1) (r+1) else 0) := by
  intro f
  change (r.factorial : ZMod p)*t.factorial*((bellQuadratic u v f).coeff r) = _
  rw [bellQuadratic, Polynomial.mkDerivation_apply,smul_eq_mul, mul_comm f.derivative, add_mul,
    Polynomial.coeff_add, mul_assoc (C u) (X^2) f.derivative, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul',
    Polynomial.coeff_C_mul, Polynomial.coeff_derivative, mul_add]
  congr 1
  · split_ifs with ge
    · obtain ⟨l,hl⟩ := Nat.exists_eq_add_of_le ge
      have eq : r=l+2 := by omega
      rw [eq]
      simp only [Nat.add_sub_cancel, show l+2-1=l+1 by omega, digitCoeff]
      have count : ((l+2).choose 2)*2 = (l+2)*(l+1) := by
        have a := Nat.choose_succ_right_eq (l+2) 1
        simpa using a
      have co := congrArg (Nat.cast : ℕ → ZMod p) count
      push_cast at co
      simp only [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
      linear_combination (u * (l.factorial : ZMod p) * (l+1) * t.factorial * f.coeff (l+1)) * -co
    · simp
  · rw [Polynomial.coeff_derivative]
    by_cases ht : 0<t
    · by_cases edge : r+1<p
      · rw [ite_eq_left ⟨ht,edge⟩]
        obtain ⟨b,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt ht)
        simp only [digitCoeff, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, Nat.succ_sub_one]
        ring
      · have eq : r+1=p := by omega
        have z : (r : ZMod p)+1 = 0 := by exact_mod_cast (show ((r+1 : ℕ) : ZMod p)=0 by rw [eq]; exact ZMod.natCast_self p)
        simp [edge,z]
    · have eq : t=0 := by omega
      have van : f.coeff (r+1)=0 := coeff_eq_zero_of_natDegree_lt ((degree_iterate hp u v k).trans_lt (by omega))
      simp [ht,van]

/-- On a homogeneous layer, one digit factorial per digit converts the
first column of the k-th power into a coefficient of the quadratic derivation. -/
theorem hurwitzLeading_pow_column (p n : ℕ) (hp : p.Prime) (odd : 2 < p) (hn : 1 < n)
    (u v : ZMod p) (k t r : ℕ) (hr : r < p) (hi : t*p+r < n) (hw : r+2*t = 1+k) :
    (hurwitzLeading p n (2*u) v ^ k) ⟨t*p+r,hi⟩ ⟨1,hn⟩ =
      digitCoeff ((bellQuadratic u v)^[k] X) t r := by
  let L := hurwitzLeading p n (2*u) v
  let c : Fin n := ⟨1,hn⟩
  induction k generalizing t r with
  | zero =>
    obtain rfl : t=0 := by omega
    obtain rfl : r=1 := by omega
    simp [digitCoeff]
  | succ k ih =>
    change (L^(k+1)) _ c = _
    rw [pow_succ', Matrix.mul_apply, Function.iterate_succ_apply', digitCoeff_step hp u v k t r hr (by omega)]
    simp only [L, hurwitzLeading_row p n t r hp odd hr hi, add_mul, Finset.sum_add_distrib]
    congr 1
    · by_cases ge : 2 ≤ r
      · rw [ite_eq_left ge]
        let j : Fin n := ⟨t*p+(r-1),by omega⟩
        rw [Finset.sum_eq_single j]
        · have pos : j.val+1=t*p+r := by dsimp [j]; omega
          rw [ite_eq_left ⟨ge,pos⟩, ih t (r-1) (by omega) (by omega) (by omega)]
        · intro l _ ne
          have no : ¬ (2 ≤ r ∧ l.val+1=t*p+r) := by
            intro e
            apply ne
            apply Fin.ext
            change l.val=t*p+(r-1)
            omega
          rw [ite_eq_right no, zero_mul]
        · simp
      · simp [ge]
    · by_cases ge : 0<t ∧ r+1<p
      · rw [ite_eq_left ge]
        have dt : (t-1)*p+p=t*p := by rw [← Nat.succ_mul, show (t-1).succ=t by omega]
        let j : Fin n := ⟨(t-1)*p+(r+1),by omega⟩
        rw [Finset.sum_eq_single j]
        · have pos : j.val+(p-1)=t*p+r := by dsimp [j]; omega
          rw [ite_eq_left ⟨ge.1,ge.2,pos⟩, ih (t-1) (r+1) ge.2 (by omega) (by omega)]
        · intro l _ ne
          have no : ¬ (0<t ∧ r+1<p ∧ l.val+(p-1)=t*p+r) := by
            intro e
            apply ne
            apply Fin.ext
            change l.val=(t-1)*p+(r+1)
            omega
          rw [ite_eq_right no, zero_mul]
        · simp
      · rcases not_and_or.mp ge with ht | hr'
        · simp [ht]
        · simp [hr']

/-- The complete first possible weight in column one, for every odd prime.
It has at most two nonzero rows, corresponding to X²Yʰ and Yʰ⁺¹. -/
theorem substMatrix_pow_first_layer_column (p h n t r : ℕ) (hp : p.Prime) (ph : p=2*h+1)
    (a : ℕ → ℤ) (hn : n ≤ p*p) (hnpos : 1<n) (hr : r<p) (hi : t*p+r<n)
    (weight : r+2*t=1+p) :
    (substMatrix a n ^ p).map (Int.cast : ℤ → ZMod p) ⟨t*p+r,hi⟩ ⟨1,hnpos⟩ =
      (r.factorial : ZMod p)*t.factorial *
        ((-((a 2 : ZMod p)*(2:ZMod p)⁻¹)*(a p : ZMod p))^h *
          ((if r=2 then (a 2 : ZMod p)*(2:ZMod p)⁻¹ else 0) + if r=0 then (a p : ZMod p) else 0)) := by
  let _ : Fact p.Prime := ⟨hp⟩
  let u : ZMod p := (a 2 : ZMod p)*(2:ZMod p)⁻¹
  let v : ZMod p := a p
  have hp2 := hp.two_le
  have odd : 2<p := by omega
  have two : (2 : ZMod p) ≠ 0 := by
    exact fun z => Nat.not_dvd_of_pos_of_lt (by decide) odd ((ZMod.natCast_eq_zero_iff 2 p).1 z)
  have x : (a 2 : ZMod p) = 2*u := by dsimp [u]; field_simp
  have w : hurwitzWeight p (t*p+r) = hurwitzWeight p 1 + p := by
    rw [hurwitzWeight_digits p t r hp.pos hr,weight]
    simp [hurwitzWeight,Nat.mod_eq_of_lt hp.one_lt,Nat.div_eq_of_lt hp.one_lt]
  have substitute : hurwitzLeading p n (a 2) (a p) = hurwitzLeading p n (2*u) v := by rw [← x]
  rw [substMatrix_pow_first_weight p n hp a hn _ _ w, substitute, hurwitzLeading_pow_column p n hp odd hnpos u v p t r hr hi weight]
  let D := bellQuadratic u v
  have const (b : ZMod p) : D (C b) = 0 := by simp [D,bellQuadratic]
  have dx : D X = C u*X^2+C v := by simp [D,bellQuadratic]
  have eq := quadratic_derivation_iterate p h hp ph D (C u) (C v) X (const _) (const _) dx
  change digitCoeff (D^[p] X) t r = _
  rw [eq, show (-(C u)*C v)^h = C ((-u*v)^h) by simp]
  simp only [digitCoeff, Polynomial.coeff_C_mul, Polynomial.coeff_add, Polynomial.coeff_X_pow,
    Polynomial.coeff_C]
  by_cases e₂ : r=2 <;> by_cases e₀ : r=0 <;>
    simp [e₂,e₀,Eq.comm,u,v]

/-- Evaluation at the frozen odd-prime corner, in the integral matrix power
mapped into ZMod p. -/
theorem odd_corner_entry (p h : ℕ) (hp : p.Prime) (ph : p=2*h+1) (a : ℕ → ℤ)
    (j : Fin (p.choose 2+2+1)) (hj : j.val = 1) :
    (substMatrix a (p.choose 2+2+1)^p).map (Int.cast : ℤ → ZMod p) (Fin.last (p.choose 2+2)) j =
      (h.factorial : ZMod p) * (-(2 : ZMod p)⁻¹)^h * (a 2 : ZMod p)^(h+1) * (a p : ZMod p)^h := by
  let _ : Fact p.Prime := ⟨hp⟩
  have hp2 := hp.two_le
  have odd : 2<p := by omega
  have two : (2 : ZMod p) ≠ 0 := by
    exact fun z => Nat.not_dvd_of_pos_of_lt (by decide) odd ((ZMod.natCast_eq_zero_iff 2 p).1 z)
  have idx := odd_corner_index p h ph
  have e := substMatrix_pow_first_layer_column p h (p.choose 2+2+1) h 2 hp ph a
    (corner_size_le_prime_square p hp) (by omega) odd (by omega) (by omega)
  have row : (Fin.last (p.choose 2+2)) = (⟨h*p+2, by omega⟩ : Fin (p.choose 2+2+1)) := Fin.ext idx
  have col : j = ⟨1,by omega⟩ := Fin.ext hj
  rw [row,col,e]
  rw [ite_eq_right (by decide : (2 : ℕ) ≠ 0), ite_eq_left rfl, add_zero,
    show Nat.factorial 2 = 2 by decide, Nat.cast_ofNat]
  rw [show -((a 2 : ZMod p)*(2:ZMod p)⁻¹)*(a p:ZMod p) =
    (-(2:ZMod p)⁻¹)*(a 2 : ZMod p)*(a p:ZMod p) by ring, mul_pow, mul_pow, pow_succ]
  field_simp

/-- Below the corner, a row of weight exactly p+1 has neither of the
two possible X-degrees. Its first-column entry therefore vanishes as well. -/
theorem column_zero_first_layer_before_corner (p h : ℕ) (hp : p.Prime) (ph : p=2*h+1)
    (a : ℕ → ℤ) (i : Fin (p.choose 2+2+1)) (before : i.val < p.choose 2+2)
    (hw : hurwitzWeight p i.val = 1+p) :
    (substMatrix a (p.choose 2+2+1)^p).map (Int.cast : ℤ → ZMod p) i ⟨1,by omega⟩ = 0 := by
  let t := i.val / p
  let r := i.val % p
  have digits : t*p+r=i.val := by
    dsimp [t,r]
    rw [Nat.mul_comm, Nat.add_comm, Nat.mod_add_div]
  have hr : r < p := Nat.mod_lt _ hp.pos
  have weight : r+2*t=1+p := hw
  have hp2 := hp.two_le
  have idx := odd_corner_index p h ph
  have large : 2<p := by omega
  have e₂ : r ≠ 2 := by
    intro eq
    have ht : t=h := by omega
    rw [ht,eq] at digits
    omega
  have e₀ : r ≠ 0 := by
    intro eq
    have ht : t=h+1 := by omega
    rw [ht,eq,Nat.add_zero,Nat.succ_mul] at digits
    omega
  let n := p.choose 2+2+1
  have hi : t*p+r < n := digits ▸ i.isLt
  have reduced := substMatrix_pow_first_layer_column p h n t r hp ph a (corner_size_le_prime_square p hp)
    (by dsimp [n]; omega) hr hi weight
  have row : (⟨t*p+r,hi⟩ : Fin n) = i := Fin.ext digits
  rw [row] at reduced
  simpa [e₂,e₀] using reduced

end EveryIntegerSubstitutionMatrixHasPThPower
