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

/-- A partition with one fewer block than labels has exactly one pair. -/
theorem partialBell_one_pair (a : ℕ → ℤ) (j : ℕ) :
    partialBell a (j+1) j = ((j+1).choose 2 : ℤ) * a 2 := by
  induction j with
  | zero => simp [partialBell]
  | succ j ih =>
    rw [partialBell]
    let terms : Finset (ℕ × ℕ) := {(0,j+1),(1,j)}
    have reduce : ∀ uv ∈ Finset.antidiagonal (j+1), uv ∉ terms →
        ((j+1).choose uv.1 : ℤ) * substCoeff a (uv.1+1) * partialBell a uv.2 j = 0 := by
      intro uv huv hout
      have sum := Finset.mem_antidiagonal.mp huv
      have lt : uv.2 < j := by
        by_contra! ge
        apply hout
        simp only [terms, Finset.mem_insert, Finset.mem_singleton]
        by_cases h : uv.1 = 0
        · exact Or.inl (Prod.ext h (by omega))
        · exact Or.inr (Prod.ext (by omega) (by omega))
      rw [partialBell_zero_of_lt _ _ _ lt, mul_zero]
    have sub : terms ⊆ Finset.antidiagonal (j+1) := by
      intro uv hu
      simp only [terms, Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl <;> apply Finset.mem_antidiagonal.mpr <;> omega
    rw [← Finset.sum_subset sub reduce]
    rw [show (j+1+1).choose 2 = (j+1).choose 1 + (j+1).choose 2 from Nat.choose_succ_succ _ _]
    simp [terms, substCoeff, ih, partialBell_diag, add_mul, add_comm]

/-- Choosing c+e blocks and marking a single nonsingleton block splits
according to which marked group contains it. -/
private theorem marked_linear_coeff (i c e : ℕ) (hc : 0 < c) (he : 0 < e) :
    (c+e).choose c * i.choose (c+e-1) =
      i.choose c * (i-c).choose (e-1) + i.choose e * (i-e).choose (c-1) := by
  have a := Nat.choose_mul (n := i) (k := c+e-1) (s := c) (by omega)
  have b := Nat.choose_mul (n := i) (k := c+e-1) (s := e) (by omega)
  rw [show c+e-1-c=e-1 by omega] at a
  rw [show c+e-1-e=c-1 by omega] at b
  rw [← a, ← b, ← Nat.mul_add, Nat.mul_comm]
  congr 1
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hc)
  have eq : (k+1+e-1).choose e = (k+e).choose k := by
    rw [show k+1+e-1=k+e by omega, Nat.choose_symm_add]
  rw [eq, show k+1+e = (k+e)+1 by omega, Nat.choose_succ_succ, Nat.add_sub_cancel, Nat.add_comm]

/-- At a gain of at most one in Hurwitz weight, only the term linear in a
nonsingleton block survives. Its integer coefficient chooses the singletons. -/
theorem partialBell_linear_of_weight (p : ℕ) (hp : p.Prime) (a : ℕ → ℤ)
    (j : ℕ) (hj : j < p*p) (i : ℕ) (hi : j < i)
    (hw : hurwitzWeight p i ≤ hurwitzWeight p j + 1) (hjpos : 0 < j) :
    (partialBell a i j : ZMod p) = (i.choose (j-1) : ZMod p) * (a (i-j+1) : ZMod p) := by
  let W := hurwitzWeight p
  let good := fun c => c < p*p → ∀ b, c < b → W b ≤ W c + 1 → 0 < c →
    (partialBell a b c : ZMod p) = (b.choose (c-1) : ZMod p) * (a (b-c+1) : ZMod p)
  have one : good 1 := by
    intro _ b hb _ _
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : b ≠ 0)
    simp [partialBell_column_one, substCoeff, show k ≠ 0 by omega]
  have prime : good p := by
    intro _ b hb hw _
    have qpos := Nat.div_pos (by omega : p ≤ b) hp.pos
    have rem := Nat.mod_add_div b p
    simp only [W, hurwitzWeight, Nat.mod_self, Nat.div_self hp.pos] at hw
    have q : b/p = 1 := by omega
    rw [q, mul_one] at rem
    have eq : b = p+1 := by omega
    rw [eq, partialBell_one_pair, Int.cast_mul, Int.cast_natCast]
    have symm : (p+1).choose (p-1) = (p+1).choose 2 := Nat.choose_symm_of_eq_add (by have := hp.two_le; omega)
    rw [symm, show p+1-p+1=2 by omega]
  have join (c e : ℕ) (hc : 0 < c) (he : 0 < e) (gc : good c) (ge : good e)
      (unit : ((c+e).choose c : ZMod p) ≠ 0) : good (c+e) := by
    intro bound b higher hw _
    let _ : Fact p.Prime := ⟨hp⟩
    have wc := weight_of_binom_ne_zero p c e hp unit
    change W (c+e) = W c + W e at wc
    rw [wc] at hw
    let terms : Finset (ℕ × ℕ) := {(c,b-c),(b-e,e)}
    let term := fun uv : ℕ × ℕ => (b.choose uv.1 : ZMod p) *
      (partialBell a uv.1 c : ZMod p) * (partialBell a uv.2 e : ZMod p)
    have subset : terms ⊆ Finset.antidiagonal b := by
      intro uv huv
      simp only [terms, Finset.mem_insert, Finset.mem_singleton] at huv
      rcases huv with rfl | rfl <;> apply Finset.mem_antidiagonal.mpr <;> omega
    have omitted (uv : ℕ × ℕ) (huv : uv ∈ Finset.antidiagonal b) (out : uv ∉ terms) : term uv = 0 := by
      have sum := Finset.mem_antidiagonal.mp huv
      by_cases van : (b.choose uv.1 : ZMod p) = 0
      · simp [term, van]
      have add : W b = W uv.1 + W uv.2 := by
        rw [← sum] at van ⊢
        exact weight_of_binom_ne_zero p _ _ hp van
      have neq₁ : uv.1 ≠ c := fun h => out (Finset.mem_insert.mpr (.inl (Prod.ext h (by omega))))
      have neq₂ : uv.2 ≠ e := fun h => out (Finset.mem_insert.mpr
        (.inr (Finset.mem_singleton.mpr (Prod.ext (by omega) h))))
      by_cases low : W uv.1 ≤ W c
      · simp [term, partialBell_zero_of_weight p hp a c (by omega) _ neq₁ low]
      · have low' : W uv.2 ≤ W e := by omega
        simp [term, partialBell_zero_of_weight p hp a e (by omega) _ neq₂ low']
    let v : ZMod p := a (b-(c+e)+1)
    have first : term (c,b-c) = (b.choose c : ZMod p) * ((b-c).choose (e-1) : ZMod p) * v := by
      by_cases zero : (b.choose c : ZMod p) = 0
      · simp [term,zero]
      have add : W b = W c + W (b-c) := by
        have eq : c+(b-c)=b := by omega
        simpa only [eq] using weight_of_binom_ne_zero p c (b-c) hp (by simpa only [eq] using zero)
      have val := ge (by omega) (b-c) (by omega) (by omega) he
      simp [term, partialBell_diag, val, v, show b-c-e = b-(c+e) by omega, mul_assoc]
    have second : term (b-e,e) = (b.choose e : ZMod p) * ((b-e).choose (c-1) : ZMod p) * v := by
      have symm := Nat.choose_symm (show e ≤ b by omega)
      by_cases zero : (b.choose (b-e) : ZMod p) = 0
      · rw [symm] at zero
        simp [term,symm,zero]
      have add : W b = W (b-e) + W e := by
        have eq : (b-e)+e=b := by omega
        simpa only [eq] using weight_of_binom_ne_zero p (b-e) e hp (by simpa only [eq] using zero)
      have val := gc (by omega) (b-e) (by omega) (by omega) hc
      simp [term, partialBell_diag, val, v, symm, show b-e-c = b-(c+e) by omega, mul_assoc]
    have marked := congrArg (Int.cast : ℤ → ZMod p) (partialBell_mark_columns a b c e)
    push_cast at marked
    change _ = ∑ uv ∈ Finset.antidiagonal b, term uv at marked
    rw [← Finset.sum_subset subset omitted] at marked
    have ne : (c,b-c) ≠ (b-e,e) := fun eq => by have := congrArg Prod.fst eq; dsimp at this; omega
    simp only [terms, Finset.sum_insert (by simpa using ne : (c,b-c) ∉ {(b-e,e)}),
      Finset.sum_singleton, first, second, ← add_mul] at marked
    have co := congrArg (Nat.cast : ℕ → ZMod p) (marked_linear_coeff b c e hc he)
    push_cast at co
    rw [← co, mul_assoc] at marked
    exact mul_left_cancel₀ unit marked
  exact two_digit_column_induction p hp good (fun _ _ _ _ h => by omega) one prime join j hj
    hj i hi hw hjpos

/-- Adding one ordinary index increases its Hurwitz weight by at most one. -/
theorem hurwitzWeight_succ_le (p j : ℕ) (hp : p.Prime) :
    hurwitzWeight p (j+1) ≤ hurwitzWeight p j + 1 := by
  have rem := Nat.mod_lt j hp.pos
  have one := hp.one_lt
  simp only [hurwitzWeight, Nat.add_mod j 1 p, Nat.mod_eq_of_lt one,
    Nat.add_div hp.pos, Nat.div_eq_of_lt one, add_zero]
  split_ifs with carry
  · rw [show j%p+1 = p by omega, Nat.mod_self]
    omega
  · rw [Nat.mod_eq_of_lt (by omega)]
    omega

/-- A nonzero linear Bell contribution at the first possible weight
uses a nonsingleton block of size two or p. -/
theorem first_weight_block_size (p i j : ℕ) (hp : p.Prime) (hj : 0 < j) (hi : j < i)
    (hw : hurwitzWeight p i ≤ hurwitzWeight p j + 1) (unit : (i.choose (j-1) : ZMod p) ≠ 0) :
    i-j+1 = 2 ∨ i-j+1 = p := by
  let s := i-j+1
  have es : (j-1)+s = i := by dsimp [s]; omega
  have add := weight_of_binom_ne_zero p (j-1) s hp (by simpa only [es] using unit)
  rw [es] at add
  have le := hurwitzWeight_succ_le p (j-1) hp
  rw [show j-1+1 = j by omega] at le
  have low : hurwitzWeight p s ≤ 2 := by omega
  have hs : 2 ≤ s := by dsimp [s]; omega
  change s = 2 ∨ s = p
  have rem := Nat.mod_add_div s p
  dsimp [hurwitzWeight] at low
  by_cases q : s / p = 0
  · rw [q,mul_zero,add_zero] at rem
    omega
  · have eq : s / p = 1 := by omega
    rw [eq,mul_one] at rem
    omega

/-- The part of J-I that raises weight exactly one, with the two surviving
block sizes shown explicitly. All entries outside this degree are zero. -/
def hurwitzLeading (p n : ℕ) (x y : ZMod p) : Matrix (Fin n) (Fin n) (ZMod p) :=
  fun i j => if 0 < j.val ∧ hurwitzWeight p i.val = hurwitzWeight p j.val + 1 then
    (i.val.choose (j.val-1) : ZMod p) *
      (if i.val = j.val+1 then x else if i.val = j.val+(p-1) then y else 0)
    else 0

/-- At the minimum rank gain for a k-step product, all contributing
entries increase rank by exactly one. -/
theorem matrix_pow_entry_eq_of_first_weight {R ι : Type*} [Semiring R] [Fintype ι] [DecidableEq ι]
    (A B : Matrix ι ι R) (rank : ι → ℕ)
    (strictA : ∀ i j, rank i ≤ rank j → A i j = 0)
    (strictB : ∀ i j, rank i ≤ rank j → B i j = 0)
    (agree : ∀ i j, rank i = rank j + 1 → A i j = B i j)
    (k : ℕ) (i j : ι) (hw : rank i = rank j + k) : (A^k) i j = (B^k) i j := by
  induction k generalizing i j with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, pow_succ, Matrix.mul_apply, Matrix.mul_apply]
    apply Finset.sum_congr rfl
    intro l _
    rcases lt_trichotomy (rank l) (rank j+1) with low | mid | high
    · rw [strictA l j (by omega), strictB l j (by omega), mul_zero, mul_zero]
    · rw [agree l j mid, ih i l (by omega)]
    · rw [matrix_pow_entry_zero_of_rank A rank strictA k i l (by omega),
        matrix_pow_entry_zero_of_rank B rank strictB k i l (by omega), zero_mul, zero_mul]

/-- The actual modular matrix power on its entire first possible weight
is computed by a matrix depending only on a₂ and aₚ. -/
theorem substMatrix_pow_first_weight (p n : ℕ) (hp : p.Prime) (a : ℕ → ℤ)
    (hn : n ≤ p*p) (i j : Fin n) (hw : hurwitzWeight p i = hurwitzWeight p j + p) :
    (substMatrix a n ^ p).map (Int.cast : ℤ → ZMod p) i j =
      (hurwitzLeading p n (a 2) (a p) ^ p) i j := by
  let _ : Fact p.Prime := ⟨hp⟩
  let _ : NeZero n := ⟨fun eq => by have hi := i.isLt; omega⟩
  let M := (substMatrix a n).map (Int.cast : ℤ → ZMod p)
  let A := M - 1
  let B := hurwitzLeading p n (a 2) (a p)
  let W := fun u : Fin n => hurwitzWeight p u.val
  have strictA (u v : Fin n) (h : W u ≤ W v) : A u v = 0 := by
    by_cases eq : u = v
    · subst v
      simp [A, M, Matrix.map_apply, substMatrix, partialBell_diag]
    · have hz := partialBell_zero_of_weight p hp a v (lt_of_lt_of_le v.isLt hn) u
          (fun he => eq (Fin.ext he)) h
      simpa [A, M, Matrix.one_apply_ne eq, Matrix.map_apply, substMatrix] using hz
  have strictB (u v : Fin n) (h : W u ≤ W v) : B u v = 0 := by
    have ne : hurwitzWeight p u.val ≠ hurwitzWeight p v.val + 1 := by change W u ≠ W v + 1; omega
    simp [B, hurwitzLeading, ne]
  have agree (u v : Fin n) (e : W u = W v + 1) : A u v = B u v := by
    have neq : u ≠ v := fun h => by simp [h] at e
    by_cases pos : 0 < v.val
    · simp only [A, M, Matrix.sub_apply, Matrix.map_apply, Matrix.one_apply_ne neq, sub_zero,
        substMatrix, Matrix.of_apply, B, hurwitzLeading, pos, true_and, show
        hurwitzWeight p u.val = hurwitzWeight p v.val + 1 from e, ↓reduceIte]
      by_cases lt : v.val < u.val
      · rw [partialBell_linear_of_weight p hp a v (lt_of_lt_of_le v.isLt hn) u lt (le_of_eq e) pos]
        by_cases zero : (u.val.choose (v.val-1) : ZMod p) = 0
        · simp [zero]
        rcases first_weight_block_size p u v hp pos lt (le_of_eq e) zero with small | prime
        · simp [show u.val=v.val+1 by omega]
        · by_cases eq : u.val = v.val+1
          · simp [eq]
          · rw [ite_eq_right eq, ite_eq_left (show u.val=v.val+(p-1) by omega), prime]
      · have lt' : u.val < v.val := by have ne := fun h => neq (Fin.ext h); omega
        rw [partialBell_zero_of_lt a _ _ lt']
        simp [show u.val ≠ v.val+1 by omega, show u.val ≠ v.val+(p-1) by have := hp.two_le; omega]
    · have val : v.val = 0 := by omega
      have positive : u.val ≠ 0 := fun h => neq (Fin.ext (h.trans val.symm))
      obtain ⟨s,hs⟩ := Nat.exists_eq_succ_of_ne_zero positive
      simp [A, M, Matrix.map_apply, substMatrix, Matrix.one_apply_ne neq, B, hurwitzLeading, val, hs,
        partialBell]
  have pe := matrix_pow_entry_eq_of_first_weight A B W strictA strictB agree p i j hw
  change (substMatrix a n ^ p).map (Int.castRingHom (ZMod p)) i j = _
  rw [Matrix.map_pow]
  change (M ^ p) i j = _
  have decomp : M=1+A := by simp [A]
  have ne : i ≠ j := fun eq => by subst j; have := hp.pos; omega
  rw [decomp, add_pow_char_of_commute p (Commute.one_left A), one_pow, Matrix.add_apply,
    Matrix.one_apply_ne ne, zero_add, pe]

/-- The odd-prime corner is the row with digits h and 2. -/
theorem odd_corner_index (p h : ℕ) (ph : p=2*h+1) : p.choose 2 + 2 = h*p+2 := by
  rw [Nat.choose_two_right, show p-1=2*h by omega, show p*(2*h)=(h*p)*2 by ring,
    Nat.mul_div_cancel _ (by decide : 0 < 2)]

theorem odd_corner_weight (p h : ℕ) (hp : p.Prime) (ph : p=2*h+1) :
    hurwitzWeight p (p.choose 2 + 2) = hurwitzWeight p 1 + p := by
  have hp2 := hp.two_le
  have large : 2 < p := by omega
  rw [odd_corner_index p h ph, Nat.mul_comm h p]
  simp [hurwitzWeight, Nat.mul_add_div hp.pos, Nat.mod_eq_of_lt large,
    Nat.div_eq_of_lt large, Nat.mod_eq_of_lt hp.one_lt, Nat.div_eq_of_lt hp.one_lt]
  omega

end EveryIntegerSubstitutionMatrixHasPThPower
