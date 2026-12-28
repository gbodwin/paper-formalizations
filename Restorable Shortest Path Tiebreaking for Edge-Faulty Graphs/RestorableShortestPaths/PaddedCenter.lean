import RestorableShortestPaths.DelaySchedule
import Mathlib.Data.Nat.BinaryRec

/-!
# A privately sampled padded cluster at one vertex

Every center draws an independent fixed-width word. Its start cost is a
geometric level times a stride. At a fixed vertex the minimum of start cost
plus distance identifies a center. Halving the winning word increases its
lead by a full stride. The map has at most two preimages because the new
winner is unique and one parity bit recovers the old word.
-/

namespace RestorableShortestPaths.Schedule.Padding

variable {n q b : Nat} [NeZero n]

def score (b : Nat) (dist : Fin n → Nat) (a : Delays n q) (i : Fin n) :=
  b * ((a i).val+1).log2 + dist i

noncomputable def winner (b : Nat) (dist : Fin n → Nat) (a : Delays n q) : Fin n :=
  Classical.choose (Finset.univ.exists_min_image (score b dist a) Finset.univ_nonempty)

theorem least (dist : Fin n → Nat) (a : Delays n q) (i : Fin n) :
    score b dist a (winner b dist a) ≤ score b dist a i :=
  (Classical.choose_spec (Finset.univ.exists_min_image (score b dist a) Finset.univ_nonempty)).2
    i (Finset.mem_univ i)

def Margin (b : Nat) (dist : Fin n → Nat) (a : Delays n q) (i : Fin n) :=
  ∀ j, j ≠ i → score b dist a i + b ≤ score b dist a j

theorem winner_of_margin (hb : 0 < b) {dist : Fin n → Nat} {a : Delays n q}
    {i : Fin n} (hi : Margin b dist a i) : winner b dist a = i := by
  by_contra he
  have h := hi _ he
  have h' := least (b := b) dist a i
  omega

def halve (x : Fin q) : Fin q := ⟨(x.val+1)/2-1,by omega⟩

theorem level_step (x : Fin q) (hx : 0 < x.val) :
    (x.val+1).log2 = ((halve x).val+1).log2+1 := by
  have hn : (x.val+1) >>> 1 ≠ 0 := by rw [Nat.shiftRight_one];omega
  have h := Nat.log2_eq_succ_log2_shiftRight hn
  rw [Nat.shiftRight_one] at h
  simpa only [halve,Nat.sub_add_cancel (show 1 ≤ (x.val+1)/2 by omega)] using h

def shift (a : Delays n q) (i : Fin n) : Delays n q := Function.update a i (halve (a i))

theorem shifted_margin (dist : Fin n → Nat) (a : Delays n q)
    (h : 0 < (a (winner b dist a)).val) :
    Margin b dist (shift a (winner b dist a)) (winner b dist a) := by
  let i := winner b dist a
  intro j hj
  have hmin := least (b := b) dist a j
  change score b dist a i ≤ score b dist a j at hmin
  change score b dist (shift a i) i + b ≤ score b dist (shift a i) j
  have hl := level_step (a i) h
  unfold score at hmin ⊢
  rw [hl,Nat.mul_succ] at hmin
  change j ≠ i at hj
  simp only [shift,Function.update_self,Function.update_of_ne hj]
  omega

noncomputable def eligible (b : Nat) (dist : Fin n → Nat) : Finset (Delays n q) := by
  classical exact Finset.univ.filter fun a => 0 < (a (winner b dist a)).val

noncomputable def padded (b : Nat) (dist : Fin n → Nat) : Finset (Delays n q) := by
  classical exact Finset.univ.filter fun a => Margin b dist a (winner b dist a)

theorem paired (hb : 0 < b) (dist : Fin n → Nat) :
    (eligible (q := q) b dist).card ≤ (padded (q := q) b dist).card * 2 := by
  classical
  let f (a : Delays n q) : Delays n q × Fin 2 :=
    let i := winner b dist a
    (shift a i,⟨((a i).val+1)%2,Nat.mod_lt _ (by decide)⟩)
  have hs (a : Delays n q) (ha : a ∈ eligible b dist) :
      winner b dist (f a).1 = winner b dist a :=
    winner_of_margin hb (shifted_margin dist a (Finset.mem_filter.mp ha).2)
  have hf : ∀ a ∈ eligible b dist, f a ∈ padded b dist ×ˢ (Finset.univ : Finset (Fin 2)) := by
    intro a ha
    apply Finset.mem_product.mpr
    refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩,Finset.mem_univ _⟩
    rw [hs a ha]
    exact shifted_margin dist a (Finset.mem_filter.mp ha).2
  have hi : Set.InjOn f ↑(eligible (q := q) b dist) := by
    intro a ha c hc he
    have hp := congrArg Prod.fst he
    have hw := (hs a ha).symm.trans ((congrArg (winner b dist) hp).trans (hs c hc))
    let i := winner b dist a
    change shift a i = shift c (winner b dist c) at hp
    rw [← hw] at hp
    change shift a i = shift c i at hp
    have h₁ : 0 < (a i).val := (Finset.mem_filter.mp ha).2
    have h₂ : 0 < (c i).val := by
      change 0 < (c (winner b dist a)).val
      rw [hw]
      exact (Finset.mem_filter.mp hc).2
    funext j
    have hv := congrFun hp j
    by_cases hji : j = i
    · subst j
      have hpar := congrArg (fun z : Delays n q × Fin 2 => z.2.val) he
      change ((a i).val+1)%2 = ((c (winner b dist c)).val+1)%2 at hpar
      rw [← hw] at hpar
      change ((a i).val+1)%2 = ((c i).val+1)%2 at hpar
      simp only [shift,Function.update_self] at hv
      have heq := congrArg Fin.val hv
      change ((a i).val+1)/2-1 = ((c i).val+1)/2-1 at heq
      exact Fin.ext (by omega)
    · simpa only [shift,Function.update_of_ne hji] using hv
  have hc := Finset.card_le_card_of_injOn f hf hi
  simpa [Finset.card_product] using hc

theorem layer_fraction (hb : 0 < b) (hq : 2*n ≤ q) (dist : Fin n → Nat) :
    q^n ≤ 4*(padded (q := q) b dist).card := by
  classical
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  let zeroWord : Fin q := ⟨0,by omega⟩
  let cap (i : Fin n) := Finset.univ.filter fun a : Delays n q => a i = zeroWord
  have hc (i : Fin n) : (cap i).card = q^(n-1) := by
    have ht := Fintype.card_filter_piFinset_const_eq_of_mem (Finset.univ : Finset (Fin q)) i
      (Finset.mem_univ zeroWord)
    simpa only [Fintype.piFinset_univ,Finset.card_univ,Fintype.card_fin,cap] using ht
  have hall : (Finset.univ : Finset (Delays n q)) ⊆
      eligible b dist ∪ Finset.univ.biUnion cap := by
    intro a _
    by_cases h : 0 < (a (winner b dist a)).val
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
    · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨winner b dist a,Finset.mem_univ _,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _,Fin.ext (show _ = 0 by omega)⟩⟩)
  have hbnd : (Finset.univ.biUnion cap).card ≤ n*q^(n-1) := by
    apply Finset.card_biUnion_le.trans
    simp [hc]
  have ht := (Finset.card_le_card hall).trans (Finset.card_union_le ..)
  have hh := paired (q := q) hb dist
  simp only [Finset.card_univ,Fintype.card_fun,Fintype.card_fin] at ht
  have hsmall : 2*(n*q^(n-1)) ≤ q^n := by
    rw [← Nat.mul_assoc]
    calc
      _ ≤ q * q^(n-1) := Nat.mul_le_mul_right _ hq
      _ = q^n := by rw [← Nat.pow_succ',show (n-1).succ = n by omega]
  omega

/-- Points up to radius D have the same winning center when its margin at the
base point is greater than 2D. Both arguments are inequalities of hop distance. -/
theorem ball_agrees (dist dist' : Fin n → Nat) {a : Delays n q} {D : Nat}
    (hpad : a ∈ padded b dist) (hscale : 2*D < b)
    (h₁ : ∀ i, dist' i ≤ dist i+D) (h₂ : ∀ i, dist i ≤ dist' i+D) :
    winner b dist' a = winner b dist a := by
  classical
  by_contra he
  let i := winner b dist a
  let j := winner b dist' a
  have hm : score b dist a i+b ≤ score b dist a j := (Finset.mem_filter.mp hpad).2 j he
  have hj : score b dist' a j ≤ score b dist' a i := least dist' a i
  have h₃ := h₁ i
  have h₄ := h₂ j
  unfold score at hm hj
  omega

end RestorableShortestPaths.Schedule.Padding
