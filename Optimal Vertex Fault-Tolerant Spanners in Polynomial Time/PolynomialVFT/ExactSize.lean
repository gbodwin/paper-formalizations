import PolynomialVFT.Reflection
noncomputable section
namespace PolynomialVFT.Range52
open Finset Polynomial Separate
attribute [local instance] Classical.propDecidable
variable {p q s d n : ℕ} [Fact p.Prime]

theorem realized (hp : p < 2*q) (a : ZMod p) (x : Fin n) (d : ℕ) :
    run p a.val d x.val = ((hashes q (p/2) d a x).val, 5*d+9) := by
  have h (z : ZMod p) : (fold q z).val = min z.val (p-z.val) :=
    ZMod.val_natCast_of_lt (by omega)
  simp only [run,horner_ops,hashes,h,fieldHash,parts,low,ZMod.val_add,
    ZMod.val_mul,horner_val,ZMod.val_natCast,Nat.mod_add_mod,Nat.add_mod_mod]

theorem unique (hp : 2 < p) (hq : p < 2*q) (hs : 2 ≤ s) (hd : 1 ≤ d) (hn : s+1 < n) :
    Function.Injective (hashes (n := n) (p := p) q s d) := by
  intro a b he
  have hm (i : ℕ) (hi : i < 2) (c : ZMod p) :
      fieldHash c (parts p s d (s+i)) = c + (↑i+1) := by
    have his : i < s := by omega
    have ht : (s+i)/s = 1 := by
      rw [Nat.add_div_left _ (by omega),Nat.div_eq_of_lt his,zero_add]
    have hu : (s+i)%s = i := by rw [Nat.add_mod_left,Nat.mod_eq_of_lt his]
    obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show d ≠ 0 by omega)
    have hp := (Fact.out : p.Prime).one_lt
    simp only [fieldHash,parts,low,ht,hu,message,eval_finsetSum,eval_monomial]
    rw [Fin.sum_univ_succ]
    have hz (k : ℕ) (j : Fin k) : digits p k 0 j = 0 := by
      induction k with
      | zero => exact Fin.elim0 j
      | succ k ih => cases j using Fin.cases <;> simp [digits,ih]
    simp [digits,Nat.div_eq_of_lt hp,hz]
  have h (i : ℕ) (hi : i < 2) :
      a + (↑i+1) = b + (↑i+1) ∨ a + (↑i+1) = -(b + (↑i+1)) := by
    have hh := ambiguity hq (congrFun he (⟨s+i,by omega⟩ : Fin n))
    simpa only [hm i hi] using hh
  rcases h 0 (by decide) with e|e
  · exact add_right_cancel e
  rcases h 1 (by decide) with f|f
  · exact add_right_cancel f
  have h2 : (2 : ZMod p) = 0 := by
    push_cast at e f
    linear_combination f - e
  have hh := congrArg ZMod.val (show ((2 : ℕ) : ZMod p) = 0 by simpa using h2)
  rw [ZMod.val_natCast_of_lt hp,ZMod.val_zero] at hh
  omega

def Rapid {V : Type} [Fintype V] (rank : V ≃ Fin (Fintype.card V)) (q : ℕ) (h : V → ZMod q) :=
  Quick rank 1 (limit q 1 (depth V)) h ∨
  ∃ p a d : ℕ, p < 2*q ∧ a < p ∧ d ≤ depth V ∧
    ∀ x, run p a d (rank x).val = ((h x).val,5*d+9)

/-- Version with the original range, explicit constants and distinct functions.
D is an integer collision factor, typically Nat.clog q n. -/
def Supply {V : Type} [Fintype V] (rank : V ≃ Fin (Fintype.card V)) (q D M : ℕ) :=
  ∃ (I : Type) (_ : Fintype I) (h : I → V → ZMod q),
    0 < Fintype.card I ∧ Fintype.card I ≤ M ∧ Function.Injective h ∧
    (∀ x y, x ≠ y → q*count (fun a => h a x = h a y) ≤ D * Fintype.card I) ∧
    (∀ i y, q*count (fun x => h i x = y) ≤ 6*Fintype.card V) ∧
    ∀ i, Rapid rank q (h i)

omit [Fact p.Prime] in
theorem room (d : ℕ) (hd : 1 ≤ d) (hp : 3*q ≤ 2*p) (hs : 2*q ≤ 3*s) :
    q^(d+1) ≤ p^d*s := by
  induction d with
  | zero => omega
  | succ d ih =>
    by_cases hh : d = 0
    · subst d
      norm_num
      nlinarith only [Nat.mul_le_mul hp hs]
    rw [pow_succ q, pow_succ p, mul_right_comm (p^d)]
    exact Nat.mul_le_mul (ih (by omega)) (by omega)

variable {V : Type} [Fintype V]

theorem folded (rank : V ≃ Fin (Fintype.card V)) (hn : q < Fintype.card V)
    (hq : 6 ≤ q) (hp : 3*q ≤ 2*p) (hu : p < 2*q) (hd : 1 ≤ d)
    (hvol : Fintype.card V ≤ q^(d+1)) (hl : d ≤ depth V)
    (hgap : 2*q*d ≤ (d+1)*p) : Supply rank q (d+1) (2*q) := by
  obtain ⟨j,hj⟩ := Nat.Prime.odd_of_ne_two (Fact.out : p.Prime) (by omega)
  have hs : 2 ≤ p/2 := by omega
  have hs' : 2*q ≤ 3*(p/2) := by omega
  let h := hashes (n := Fintype.card V) (p := p) q (p/2) d
  refine ⟨ZMod p,_,fun a => h a ∘ rank,Fintype.card_pos,by rw [ZMod.card];omega,?_,?_,?_,
    fun i => Or.inr ⟨p,i.val,d,hu,i.val_lt,hl,fun x => realized hu i (rank x) d⟩⟩
  · intro a b hab
    apply unique (n := Fintype.card V) (p := p) (q := q) (by omega) hu hs hd (by omega)
    funext z
    simpa [h] using congrFun hab (rank.symm z)
  · intro x y hxy
    rw [ZMod.card]
    exact (Nat.mul_le_mul_left _ (collision (p := p) (by omega) (by omega) hu
      (hvol.trans (room d hd hp hs')) _ _ (rank.injective.ne hxy))).trans
        (by nlinarith only [hgap])
  · intro a y
    have hv : count (fun x => (h a ∘ rank) x = y) ≤ count (fun z => h a z = y) := by
      rw [count_def,count_def]
      apply card_le_card_of_injOn rank
      · exact fun _ hx => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2⟩
      · exact rank.injective.injOn
    refine (Nat.mul_le_mul_left q (hv.trans (fiber (p := p) (by omega) (by omega) hu d a y))).trans ?_
    nlinarith only [Nat.mul_le_mul_right (Fintype.card V/(p/2)) hs',
      Nat.mul_div_le (Fintype.card V) (p/2),hn]
end PolynomialVFT.Range52
