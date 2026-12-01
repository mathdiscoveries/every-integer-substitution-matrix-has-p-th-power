/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import EveryIntegerSubstitutionMatrixHasPThPower.IntegralJetPower
public import Mathlib.RingTheory.Nilpotent.Exp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

set_option autoImplicit false

@[expose] public noncomputable section

namespace EveryIntegerSubstitutionMatrixHasPThPower

open IsNilpotent (exp exp_zero exp_eq_sum exp_add_of_commute)

/-- Integer multiples of nilpotent time give powers of the exponential. -/
theorem jet_exp_nsmul {A : Type*} [Ring A] [Algebra ℚ A] (D : A)
    (nil : IsNilpotent D) (k : ℕ) : exp (k • D) = (exp D)^k := by
  induction k with
  | zero => simp [exp_zero]
  | succ k ih =>
    rw [succ_nsmul, exp_add_of_commute ((Commute.refl D).smul_left k) _ nil, ih, pow_succ]
    obtain ⟨r,hr⟩ := nil
    exact ⟨r, by rw [smul_pow,hr,smul_zero]⟩

private theorem matrix_int_cast_sum {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : ℕ → Matrix ι ι ℤ) (m : ℕ) :
    (∑ k ∈ Finset.range m, B k).map (Int.castRingHom ℚ) =
      ∑ k ∈ Finset.range m, (B k).map (Int.castRingHom ℚ) := by
  ext i j
  simp [Matrix.sum_apply]

/-- The p-th power of the integral jet exponential differs from the identity
by a multiple of p after clearing a single denominator coprime to p. -/
theorem jet_exponential_pow (p h n : ℕ) (hp : p.Prime) (ph : p=2*h+1)
    (hn : n ≤ h*p+2) (bound : n<p^2) (v : ℕ → ℤ) (v₀ : v 0=0) (v₁ : v 1=0) :
    ∃ c : ℕ, p.Coprime c ∧ ∃ B : Matrix (Fin n) (Fin n) ℤ,
      c • ((exp ((jetDerivationMatrix v n).map (Int.castRingHom ℚ)))^p - 1) =
        p • B.map (Int.castRingHom ℚ) := by
  let D := jetDerivationMatrix v n
  let φ := Int.castRingHom ℚ
  let E := D.map φ
  have nil : D^n=0 := Matrix.ext fun i j => matrix_pow_entry_zero_of_rank D Fin.val
    (jetDerivationMatrix_strict v v₀ v₁ n) n i j (by have := i.isLt; omega)
  have nilE : E^n=0 := by
    rw [show E=D.map φ from rfl, ← Matrix.map_pow, nil]
    ext i j; exact map_zero φ
  obtain ⟨c,hc,integral⟩ := jet_divided_power_integral p h n n hp ph hn bound v v₀ v₁
  classical
  let B (k : ℕ) : Matrix (Fin n) (Fin n) ℤ :=
    if h : k≤n then (integral k h).choose else 0
  have eqB (k : ℕ) (hk : k≤n) : c • D^k=k.factorial • B k := by
    simpa [B,hk] using (integral k hk).choose_spec
  have qB (k : ℕ) (hk : k≤n) (i j : Fin n) :
      (c : ℚ)*(E^k) i j = (k.factorial : ℚ)*((B k i j : ℤ) : ℚ) := by
    have eq := congrArg (fun M : Matrix (Fin n) (Fin n) ℤ => M i j) (eqB k hk)
    change c • (D^k) i j = k.factorial • B k i j at eq
    simp only [nsmul_eq_mul] at eq
    change _ * ((D.map φ)^k) i j = _
    rw [← Matrix.map_pow]
    change (c : ℚ) * (((D^k) i j : ℤ) : ℚ) = _
    exact_mod_cast eq
  let H (k : ℕ) := p^k • B (k+1)
  refine ⟨c,hc,∑ k ∈ Finset.range n, H k,?_⟩
  change c • ((exp E)^p-1) = p • (∑ k ∈ Finset.range n, H k).map φ
  rw [← jet_exp_nsmul E ⟨n,nilE⟩ p,
    exp_eq_sum (k:=n+1) (by rw [smul_pow, pow_succ E n, nilE, zero_mul, smul_zero]),
    Finset.sum_range_succ', matrix_int_cast_sum]
  simp only [Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero, one_smul, add_sub_cancel_right,
    Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  ext i j
  have h := qB (k+1) (Finset.mem_range.mp hk) i j
  change (c:ℕ) • (((k+1).factorial : ℚ)⁻¹ * (((p • E)^(k+1)) i j)) =
    p • (((p^k • B (k+1) i j : ℤ)) : ℚ)
  rw [smul_pow]
  simp only [Matrix.smul_apply, nsmul_eq_mul, Nat.cast_pow, Int.cast_mul, Int.cast_pow, Int.cast_natCast]
  field_simp
  linear_combination (p:ℚ)^(k+1) * h

/-- An integer matrix represented by such an exponential has p-th power
equal to the identity modulo p. -/
theorem jet_exponential_integral_pow_mod (p h n : ℕ) (hp : p.Prime) (ph : p=2*h+1)
    (hn : n ≤ h*p+2) (bound : n<p^2) (v : ℕ → ℤ) (v₀ : v 0=0) (v₁ : v 1=0)
    (J : Matrix (Fin n) (Fin n) ℤ)
    (flow : J.map (Int.castRingHom ℚ) = exp ((jetDerivationMatrix v n).map (Int.castRingHom ℚ))) :
    (J^p).map (Int.castRingHom (ZMod p)) = 1 := by
  obtain ⟨c,hc,B,e⟩ := jet_exponential_pow p h n hp ph hn bound v v₀ v₁
  rw [← flow, ← Matrix.map_pow] at e
  have integer (i j : Fin n) : (c:ℤ) * ((J^p) i j - (1 : Matrix (Fin n) (Fin n) ℤ) i j) =
      (p:ℤ) * B i j := by
    have hq := congrArg (fun M : Matrix (Fin n) (Fin n) ℚ => M i j) e
    simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.map_apply, Int.coe_castRingHom,
      nsmul_eq_mul, Matrix.one_apply] at hq ⊢
    split_ifs at hq ⊢ <;> exact_mod_cast hq
  let _ : Fact p.Prime := ⟨hp⟩
  have nz : (c : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact hp.coprime_iff_not_dvd.mp hc
  ext i j
  have red := congrArg (fun z : ℤ => (z : ZMod p)) (integer i j)
  simp only [Int.cast_mul, Int.cast_natCast, Int.cast_sub, CharP.cast_eq_zero (ZMod p) p,
    zero_mul, mul_eq_zero, nz, false_or, sub_eq_zero] at red
  rw [Matrix.one_apply] at red ⊢
  split_ifs at red ⊢ <;> simpa using red

/-- A denominator coprime to p may be cleared in the time parameter of an
exponential representation. Every unipotent block smaller than p² has
p²-th power one, so this clearing preserves the p-th power criterion. -/
theorem substMatrix_pow_of_cleared_exponential (p h n q : ℕ) (hp : p.Prime) (ph : p=2*h+1)
    (hn : n ≤ h*p+2) (bound : n<p^2) (hq : p.Coprime q) (a v : ℕ → ℤ)
    (v₀ : v 0=0) (v₁ : v 1=0)
    (flow : ((substMatrix a n)^q).map (Int.castRingHom ℚ) =
      exp ((jetDerivationMatrix v n).map (Int.castRingHom ℚ))) :
    ((substMatrix a n)^p).map (Int.castRingHom (ZMod p)) = 1 := by
  let _ : Fact p.Prime := ⟨hp⟩
  by_cases empty : n=0
  · subst n; exact Subsingleton.elim _ _
  let _ : Nonempty (Fin n) := ⟨⟨0,Nat.pos_of_ne_zero empty⟩⟩
  let M := (substMatrix a n).map (Int.castRingHom (ZMod p))
  have prime := jet_exponential_integral_pow_mod p h n hp ph hn bound v v₀ v₁ _ flow
  rw [← pow_mul, Nat.mul_comm q p, pow_mul, Matrix.map_pow, Matrix.map_pow] at prime
  change (M^p)^q = 1 at prime
  have strict (i j : Fin n) (le : i.val≤j.val) : (M-1) i j=0 := by
    rcases le.lt_or_eq with lt | eq
    · have ne : i≠j := fun e => lt.ne (congrArg Fin.val e)
      simp [M, Matrix.one_apply_ne ne, Matrix.map_apply, substMatrix, partialBell_zero_of_lt a _ _ lt]
    · obtain rfl : i=j := Fin.ext eq
      simp [M, Matrix.map_apply, substMatrix, partialBell_diag]
  have van : (M-1)^(p^2)=0 := Matrix.ext fun i j => matrix_pow_entry_zero_of_rank
    (M-1) Fin.val strict _ i j (by have := i.isLt; omega)
  rw [sub_pow_char_pow_of_commute p 2 (Commute.one_right M),one_pow,sub_eq_zero] at van
  have pp : (M^p)^p=1 := by rwa [← pow_mul, ← pow_two]
  have divides := Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one pp) (orderOf_dvd_of_pow_eq_one prime)
  rw [hq.gcd_eq_one] at divides
  rw [Matrix.map_pow]
  exact orderOf_eq_one_iff.mp (Nat.dvd_one.mp divides)

/-- Transfer the identity on a leading block to an off-diagonal entry in the
first column of the block one size larger. -/
theorem column_zero_of_leading_identity (p d : ℕ) (a : ℕ → ℤ) (hd : 1<d)
    (eqn : ((substMatrix a d)^p).map (Int.castRingHom (ZMod p)) = 1)
    (u : Fin (d+1)) (before : u.val<d) (off : 1<u.val) :
    ((substMatrix a (d+1))^p).map (Int.cast : ℤ → ZMod p) u ⟨1, by omega⟩ = 0 := by
  let row : Fin d := ⟨u.val,before⟩
  let col : Fin d := ⟨1,hd⟩
  have ne : row≠col := fun eq => off.ne' (congrArg Fin.val eq)
  have zero := (congrArg (fun M : Matrix (Fin d) (Fin d) (ZMod p) => M row col) eqn).trans
    (Matrix.one_apply_ne ne)
  have principal := StirlingSmall.principal_pow (Nat.le_succ d) (substMatrix a (d+1))
    (fun i j lt => partialBell_zero_of_lt a _ _ lt) p
  change (substMatrix a d)^p = _ at principal
  change (((substMatrix a d)^p) row col : ZMod p)=0 at zero
  rw [principal] at zero
  exact zero

end EveryIntegerSubstitutionMatrixHasPThPower
