/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import EveryIntegerSubstitutionMatrixHasPThPower.JetExponential

set_option autoImplicit false

@[expose] public noncomputable section

namespace EveryIntegerSubstitutionMatrixHasPThPower

open IsNilpotent

private theorem jet_column_one {R : Type*} [CommRing R] (v : ℕ → R)
    {n : ℕ} (one : 1<n) (i : Fin n) :
    jetDerivationMatrix v n i ⟨1,one⟩ = v i.val := by
  unfold jetDerivationMatrix
  rw [Finset.sum_eq_single (i.val,0)]
  · simp
  · intro ab hab ne
    have := Finset.mem_antidiagonal.mp hab
    have nz : ab.2 ≠ 0 := fun e => ne (Prod.ext (by omega) e)
    simp [nz]
  · simp

private theorem jet_entry_agree {n m : ℕ} (v w : ℕ → ℚ)
    (agree : ∀ t<m, v t=w t) (i j : Fin n) (row : i.val≤m)
    (col : 1≤j.val) (interior : i.val<m ∨ 1<j.val) :
    jetDerivationMatrix v n i j = jetDerivationMatrix w n i j := by
  unfold jetDerivationMatrix
  apply Finset.sum_congr rfl
  intro ab hab
  have := Finset.mem_antidiagonal.mp hab
  split_ifs with hit
  · rw [agree _ (by omega)]
  · rfl

private theorem jet_pow_agree {n m : ℕ} (v w : ℕ → ℚ)
    (v₀ : v 0=0) (v₁ : v 1=0) (w₀ : w 0=0) (w₁ : w 1=0)
    (agree : ∀ t<m, v t=w t) (k : ℕ) (i j : Fin n)
    (row : i.val≤m) (col : 1≤j.val) (interior : i.val<m ∨ 1<j.val ∨ 2≤k) :
    (jetDerivationMatrix v n ^ k) i j = (jetDerivationMatrix w n ^ k) i j := by
  induction k generalizing i j with
  | zero => simp
  | succ k ih =>
    by_cases zero : k=0
    · subst k
      simpa only [Nat.zero_add, pow_one] using jet_entry_agree v w agree i j row col (by omega)
    rw [pow_succ', pow_succ', Matrix.mul_apply, Matrix.mul_apply]
    apply Finset.sum_congr rfl
    intro t _
    by_cases above : i.val≤t.val
    · rw [jetDerivationMatrix_strict _ v₀ v₁ _ _ _ above,
          jetDerivationMatrix_strict _ w₀ w₁ _ _ _ above, zero_mul, zero_mul]
    by_cases below : t.val≤j.val
    · rw [matrix_pow_entry_zero_of_rank _ Fin.val (jetDerivationMatrix_strict _ v₀ v₁ _) k t j
            (by omega),
          matrix_pow_entry_zero_of_rank _ Fin.val (jetDerivationMatrix_strict _ w₀ w₁ _) k t j
            (by omega), mul_zero, mul_zero]
    rw [jet_entry_agree v w agree i t row (by omega) (.inr (by omega)),
        ih t j (by omega) col (.inl (by omega))]

/-- Changing coefficient m of an order-two vector field changes the m-th
entry of its exponential's first column by the same amount. Every earlier
entry stays fixed, regardless of changes above m. -/
theorem jet_exponential_column_difference {n m : ℕ} (one : 1<n) (v w : ℕ → ℚ)
    (v₀ : v 0=0) (v₁ : v 1=0) (w₀ : w 0=0) (w₁ : w 1=0)
    (agree : ∀ t<m, v t=w t) (i : Fin n) (row : i.val≤m) :
    exp (jetDerivationMatrix v n) i ⟨1,one⟩ - exp (jetDerivationMatrix w n) i ⟨1,one⟩ =
      v i.val-w i.val := by
  have nil (u : ℕ → ℚ) (u₀ : u 0=0) (u₁ : u 1=0) : jetDerivationMatrix u n ^ (n+2)=0 :=
    Matrix.ext fun x y => matrix_pow_entry_zero_of_rank _ Fin.val
      (jetDerivationMatrix_strict _ u₀ u₁ _) _ x y (by have := x.isLt; omega)
  rw [exp_eq_sum (nil v v₀ v₁), exp_eq_sum (nil w w₀ w₁)]
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  rw [← Finset.sum_sub_distrib, Finset.sum_range_succ', Finset.sum_range_succ']
  have vanish : ∀ t ∈ Finset.range n,
      ((t+1+1).factorial : ℚ)⁻¹ * (jetDerivationMatrix v n ^ (t+1+1)) i ⟨1,one⟩ -
      ((t+1+1).factorial : ℚ)⁻¹ * (jetDerivationMatrix w n ^ (t+1+1)) i ⟨1,one⟩ = 0 := by
    intro t _
    rw [jet_pow_agree v w v₀ v₁ w₀ w₁ agree _ i ⟨1,one⟩ row le_rfl (.inr (.inr (by omega))), sub_self]
  rw [Finset.sum_eq_zero vanish]
  simp [jet_column_one]

/-- Clear a common denominator from all entries of an exponential. The power
of q clears the successive times 1/q in the finite exponential series. -/
theorem jet_exponential_clear_entries (p h n q : ℕ) (hp : p.Prime)
    (ph : p=2*h+1) (hn : n≤h*p+2) (bound : n<p^2) (hq : p.Coprime q)
    (v : ℕ → ℚ) (u : ℕ → ℤ) (v₀ : v 0=0) (v₁ : v 1=0)
    (clear : ∀ i, (q:ℚ)*v i=(u i:ℚ)) :
    ∃ b : ℕ, p.Coprime b ∧ ∀ i j : Fin n, ∃ z : ℤ,
      (b:ℚ)*exp (jetDerivationMatrix v n) i j = z := by
  have zero (t : ℕ) (ht : v t=0) : u t=0 := by
    exact_mod_cast (show (u t:ℚ)=0 by rw [← clear, ht, mul_zero])
  obtain ⟨c,hc,integral⟩ := jet_divided_power_integral p h n n hp ph hn bound u (zero 0 v₀) (zero 1 v₁)
  let D := jetDerivationMatrix v n
  let U := jetDerivationMatrix u n
  have scale : (q:ℚ) • D = U.map (Int.castRingHom ℚ) := by
    rw [show U.map (Int.castRingHom ℚ) = _ from jetDerivationMatrix_map _ u n]
    ext i j
    change (q:ℚ) * (∑ ab ∈ Finset.antidiagonal i.val, _) = ∑ ab ∈ Finset.antidiagonal i.val, _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro ab _
    split_ifs <;> simp [← clear, mul_left_comm]
  have nil : D^n=0 := Matrix.ext fun i j => matrix_pow_entry_zero_of_rank _ Fin.val
    (jetDerivationMatrix_strict _ v₀ v₁ _) _ i j (by have := i.isLt; omega)
  refine ⟨q^n*c, hq.pow_right n |>.mul_right hc, ?_⟩
  intro i j
  classical
  let B (k : ℕ) := if h : k≤n then (integral k h).choose else 0
  refine ⟨∑ k ∈ Finset.range n, (q:ℤ)^(n-k)*B k i j, ?_⟩
  rw [exp_eq_sum nil, Matrix.sum_apply, Finset.mul_sum, Int.cast_sum]
  apply Finset.sum_congr rfl
  intro k hk
  have kn := (Finset.mem_range.mp hk).le
  have eqB : c • U^k=k.factorial • B k := by simpa [B,kn] using (integral k kn).choose_spec
  have entry := congrArg (fun M : Matrix (Fin n) (Fin n) ℤ => M i j) eqB
  change c • (U^k) i j = k.factorial • B k i j at entry
  simp only [nsmul_eq_mul] at entry
  have rat : (c:ℚ)*(((U^k) i j:ℤ):ℚ)=(k.factorial:ℚ)*(B k i j:ℚ) := by
    exact_mod_cast entry
  have power := congrArg (fun M : Matrix (Fin n) (Fin n) ℚ => (M^k) i j) scale
  change (((q:ℚ) • D)^k) i j = ((U.map (Int.castRingHom ℚ))^k) i j at power
  rw [smul_pow, ← Matrix.map_pow] at power
  change (q:ℚ)^k*(D^k) i j=(((U^k) i j:ℤ):ℚ) at power
  rw [← power] at rat
  have splitq : (q:ℚ)^n=(q:ℚ)^(n-k)*(q:ℚ)^k := by
    rw [← pow_add, Nat.sub_add_cancel kn]
  simp only [Matrix.smul_apply, smul_eq_mul, Nat.cast_mul, Nat.cast_pow,
    Int.cast_mul, Int.cast_pow, Int.cast_natCast]
  rw [splitq]
  field_simp
  linear_combination (q:ℚ)^(n-k) * rat

/-- Below the critical dimension, an arbitrary integral tangent-to-identity
first column is the exponential of a vector field with a single p-coprime
denominator. The induction adjusts one divided-power coefficient at a time. -/
theorem jet_interpolate_column (p h n : ℕ) (hp : p.Prime) (ph : p=2*h+1)
    (hn : n≤h*p+2) (bound : n<p^2) (one : 1<n) (a : Fin n → ℤ)
    (a₀ : a ⟨0,by omega⟩=0) (a₁ : a ⟨1,one⟩=1) :
    ∃ (v : ℕ → ℚ) (q : ℕ) (u : ℕ → ℤ), p.Coprime q ∧
      v 0=0 ∧ v 1=0 ∧ (∀ t, (q:ℚ)*v t=(u t:ℚ)) ∧
      ∀ i : Fin n, exp (jetDerivationMatrix v n) i ⟨1,one⟩=(a i:ℚ) := by
  let columnThrough (m : ℕ) (v : ℕ → ℚ) :=
    ∀ i : Fin n, i.val<m → exp (jetDerivationMatrix v n) i ⟨1,one⟩=(a i:ℚ)
  have init : columnThrough 2 (fun _ => 0) := by
    have dz : jetDerivationMatrix (fun _ => (0:ℚ)) n=0 := by
      ext i j
      simp [jetDerivationMatrix]
    intro i hi
    rw [dz, exp_zero]
    by_cases eq : i=⟨1,one⟩
    · subst i; simp [a₁]
    · have zero : i=⟨0,by omega⟩ := Fin.ext (by
        have : i.val≠1 := fun e => eq (Fin.ext e)
        change i.val=0
        omega)
      rw [Matrix.one_apply_ne eq, zero, a₀, Int.cast_zero]
  have build (k : ℕ) : ∃ (v : ℕ → ℚ) (q : ℕ) (u : ℕ → ℤ), p.Coprime q ∧
      v 0=0 ∧ v 1=0 ∧ (∀ t, (q:ℚ)*v t=(u t:ℚ)) ∧ columnThrough (k+2) v := by
    induction k with
    | zero => exact ⟨_,1,fun _ => 0,by simp,rfl,rfl,by simp,init⟩
    | succ k ih =>
      obtain ⟨v,q,u,hq,v₀,v₁,clear,prev⟩ := ih
      let m := k+2
      by_cases inside : m<n
      · let row : Fin n := ⟨m,inside⟩
        let old := exp (jetDerivationMatrix v n) row ⟨1,one⟩
        obtain ⟨b,hb,allEntries⟩ := jet_exponential_clear_entries p h n q hp ph hn bound hq v u v₀ v₁ clear
        obtain ⟨z,hz⟩ := allEntries row ⟨1,one⟩
        change (b:ℚ)*old=z at hz
        let w (t : ℕ) := if t=m then v t+(a row:ℚ)-old else v t
        have w₀ : w 0=0 := by simp [w,m,v₀]
        have w₁ : w 1=0 := by simp [w,m,v₁]
        have earlier (t : ℕ) (lt : t<m) : w t=v t := ite_eq_right lt.ne
        let numer (t : ℕ) : ℤ :=
          if t=m then b*u t + (q:ℤ)*((b:ℤ)*a row-z) else b*u t
        refine ⟨w,q*b,numer,hq.mul_right hb,w₀,w₁,?_,?_⟩
        · intro t
          by_cases eq : t=m
          · simp only [w,numer,eq,ite_eq_left,Nat.cast_mul,Int.cast_add,Int.cast_mul,Int.cast_sub,Int.cast_natCast]
            rw [← clear, ← hz]
            ring
          · simp only [w,numer,ite_eq_right eq,Nat.cast_mul,Int.cast_mul,Int.cast_natCast]
            rw [← clear]
            ring
        · intro i hi
          have le : i.val≤m := by dsimp [m]; omega
          have diff := jet_exponential_column_difference one w v w₀ w₁ v₀ v₁ earlier i le
          rcases le.lt_or_eq with lt | eq
          · rw [earlier _ lt,sub_self,sub_eq_zero] at diff
            exact diff.trans (prev i lt)
          · have e : i=row := Fin.ext eq
            subst i
            change exp (jetDerivationMatrix w n) row ⟨1,one⟩ - old = w m-v m at diff
            simp only [w, ite_eq_left rfl] at diff
            linarith
      · refine ⟨v,q,u,hq,v₀,v₁,clear,fun i _ => prev i ?_⟩
        have := i.isLt
        dsimp [m] at inside
        omega
  obtain ⟨v,q,u,hq,v₀,v₁,clear,matched⟩ := build n
  exact ⟨v,q,u,hq,v₀,v₁,clear,fun i => matched i (by have := i.isLt; omega)⟩

end EveryIntegerSubstitutionMatrixHasPThPower
