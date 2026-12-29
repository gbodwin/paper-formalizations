import VeryFaulty.Directed
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

namespace VeryFaulty.Weighted.Directed
open Finset Sum
variable {V : Type} {G H : Arcs V} {w : V × V → ℝ} {s t x : V} {a b : ℝ}

def Travel (G : Arcs V) (w : V × V → ℝ) (s t : V) (a : ℝ) : Prop :=
  ∃ d, Path G w s t d ∧ (ofLex d).1 = a

theorem Travel.nil : Travel G w s s 0 := ⟨_,.nil,rfl⟩

theorem Travel.step (p : Travel G w s x a) (h : (x,t) ∈ G) :
    Travel G w s t (a+w (x,t)) := by
  obtain ⟨_,r,rfl⟩ := p
  exact ⟨_,r.step h,rfl⟩

theorem Travel.join (p : Travel G w s x a) (q : Travel G w x t b) :
    Travel G w s t (a+b) := by
  obtain ⟨_,r,rfl⟩ := p
  obtain ⟨_,l,rfl⟩ := q
  exact ⟨_,r.join l,rfl⟩

theorem Travel.nonneg (p : Travel G w s t a) (hw : ∀ i ∈ G, 0 ≤ w i) : 0 ≤ a := by
  obtain ⟨_,r,rfl⟩ := p
  exact project (r.nonneg hw)

namespace Selector
variable {m : ℕ}
abbrev Node (m : ℕ) (V : Type) := Fin (m+1) ⊕ V
abbrev src (m : ℕ) (V : Type) : Node m V := inl 0
abbrev dst (m : ℕ) (V : Type) : Node m V := inl (Fin.last m)
abbrev cut (V : Type) (i : Fin m) : Node m V × Node m V := (inl i.castSucc,inl i.succ)
abbrev liftArc (m : ℕ) (r : V × V) : Node m V × Node m V := (inr r.1,inr r.2)
def toll (m : ℕ) (W : ℝ) (w : V × V → ℝ) : Node m V × Node m V → ℝ
  | (.inl _, .inl _) => 0
  | (.inl i, .inr _) => ((m : ℝ) - i.val)*W
  | (.inr _, .inl i) => ((i.val : ℝ)-1)*W
  | (.inr x, .inr y) => w (x,y)

variable [DecidableEq V]
def network (K : Arcs V) (P : Fin m → V × V) : Arcs (Node m V) :=
  univ.image (cut V) ∪ (univ.image fun i => (inl i.castSucc,inr (P i).1)) ∪
    (univ.image fun i => (inr (P i).2,inl i.succ)) ∪ K.image (liftArc m)

def core (K : Arcs V) (H : Arcs (Node m V)) : Arcs V :=
  K.filter fun r => liftArc m r ∈ H

theorem core_card (K : Arcs V) (H : Arcs (Node m V)) : (core K H).card ≤ H.card := by
  apply card_le_card_of_injOn (liftArc m)
  · exact fun _ h => (mem_filter.mp h).2
  · rintro ⟨_,_⟩ _ ⟨_,_⟩ _ he
    simpa [liftArc] using he

variable {P : Fin m → V × V} {K : Arcs V} {W : ℝ}

theorem arcs {a b : Node m V} (h : (a,b) ∈ network K P) :
    (∃ i : Fin m, a = inl i.castSucc ∧ b = inl i.succ) ∨
    (∃ i, a = inl i.castSucc ∧ b = inr (P i).1) ∨
    (∃ i, a = inr (P i).2 ∧ b = inl i.succ) ∨
    ∃ x y, (x,y) ∈ K ∧ a = inr x ∧ b = inr y := by
  simp only [network,mem_union,mem_image,mem_univ,true_and] at h
  rcases h with ((⟨i,hi⟩|⟨i,hi⟩)|⟨i,hi⟩)|⟨⟨x,y⟩,hk,hi⟩
  · exact .inl ⟨i,Prod.mk.inj hi.symm⟩
  · exact .inr (.inl ⟨i,Prod.mk.inj hi.symm⟩)
  · exact .inr (.inr (.inl ⟨i,Prod.mk.inj hi.symm⟩))
  · exact .inr (.inr (.inr ⟨x,y,hk,Prod.mk.inj hi.symm⟩))

theorem nn (hw : ∀ i ∈ K, 0 ≤ w i) (hW : 0 < W) :
    ∀ i ∈ network K P, 0 ≤ toll m W w i := by
  rintro ⟨a,b⟩ h
  rcases arcs h with ⟨j,rfl,rfl⟩|⟨j,rfl,rfl⟩|⟨j,rfl,rfl⟩|⟨x,y,hk,rfl,rfl⟩
  · exact le_rfl
  · exact mul_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr j.isLt.le)) hW.le
  · simp [toll]; positivity
  · exact hw _ hk

theorem spine (P : Fin m → V × V) (K : Arcs V) (i j : Fin m) :
    cut V i ∈ network K P ∧ (i ≠ j → cut V i ∈ (network K P).erase (cut V j)) := by
  have h : cut V i ∈ network K P := by simp [network,cut]
  exact ⟨h,fun hn => mem_erase.mpr ⟨fun he => hn (by simpa [cut] using he),h⟩⟩

theorem realize (i : Fin m) (p : Travel K w (P i).1 (P i).2 a) :
    Travel ((network K P).erase (cut V i)) (toll m W w) (src m V) (dst m V) (m*W+a) := by
  let E := (network K P).erase (cut V i)
  let C := toll m W w
  have left (z : Fin (m+1)) (hz : z.val ≤ i.val) : Travel E C (src m V) (inl z) 0 := by
    induction z using Fin.induction with
    | zero => exact .nil
    | succ j ih =>
      have step := (ih (by simp only [Fin.val_castSucc]; simp only [Fin.val_succ] at hz; omega)).step
        ((spine P K j i).2 (by simp only [Fin.val_succ] at hz; omega))
      simpa [C,toll,cut,E] using step
  have right (z : Fin (m+1)) (hz : i.val < z.val) : Travel E C (inl z) (dst m V) 0 := by
    induction z using Fin.reverseInduction with
    | last => exact .nil
    | cast j ih =>
      have step := (Travel.step (Travel.nil (w := C)) ((spine P K j i).2
        (by simp only [Fin.val_castSucc] at hz; omega))).join
        (ih (by simp only [Fin.val_succ]; simp only [Fin.val_castSucc] at hz; omega))
      simpa [C,toll,cut,E] using step
  have liftP {x y a} (q : Path K w x y a) : Path E C (inr x) (inr y) a := by
    induction q with
    | nil => exact .nil
    | @step u v b _ h ih =>
      have h' : (inr u,inr v) ∈ E := mem_erase.mpr ⟨by simp [cut],
        mem_union_right _ (mem_image_of_mem (liftArc m) h)⟩
      exact ih.step h'
  obtain ⟨d,q,rfl⟩ := p
  have hl : (inl i.castSucc,inr (P i).1) ∈ E := by
    apply mem_erase.mpr
    refine ⟨by simp [cut],mem_union_left _ (mem_union_left _ (mem_union_right _ ?_))⟩
    exact mem_image.mpr ⟨i,mem_univ _,rfl⟩
  have hr : (inr (P i).2,inl i.succ) ∈ E := by
    apply mem_erase.mpr
    refine ⟨by simp [cut],mem_union_left _ (mem_union_right _ ?_)⟩
    exact mem_image.mpr ⟨i,mem_univ _,rfl⟩
  have t : Travel E C (inr (P i).1) (inr (P i).2) (ofLex d).1 := ⟨_,liftP q,rfl⟩
  have hh := ((((left i.castSucc le_rfl).step hl).join t).step hr).join
    (right i.succ (Nat.lt_succ_self _))
  convert hh using 1
  simp [C,toll]
  ring

/-- In any cheap surviving walk, after its last exit from the left
prefix of the spine it must have completed the designated core demand
or be inside the core with the entrance toll still accounted for. -/
theorem extract (hw : ∀ j ∈ K, 0 ≤ w j) (hW : 0 < W) (ha : a < W)
    (H : Arcs (Node m V)) (sub : H ⊆ network K P) (i : Fin m)
    (p : Within Prod.mk (H.erase (cut V i)) (toll m W w) (src m V) (dst m V) (m*W+a)) :
    Within Prod.mk (core K H) w (P i).1 (P i).2 a := by
  by_contra hn
  let C := toll m W w
  let E := H.erase (cut V i)
  have nnE : ∀ j ∈ E, 0 ≤ C j := fun j h => nn hw hW j (sub (mem_erase.mp h).2)
  have inv {z d} (q : Path E C (src m V) z d) (hd : (ofLex d).1 ≤ m*W+a) :
      match z with
      | inl j => j.val ≤ i.val
      | inr x => ∃ j : Fin m, j ≤ i ∧ ∃ b, Travel (core K H) w (P j).1 x b ∧
          ((m : ℝ)-j.val)*W+b ≤ (ofLex d).1 := by
    induction q with
    | nil => exact Nat.zero_le _
    | @step u v l q he ih =>
      have hcost : (ofLex l).1 + C (u,v) ≤ m*W+a := hd
      have hpos : (0 : ℝ) ≤ (ofLex l).1 := project (q.nonneg nnE)
      specialize ih ((le_add_of_nonneg_right (nnE _ he)).trans hcost)
      obtain ⟨hne,hh⟩ := mem_erase.mp he
      rcases arcs (sub hh) with ⟨j,rfl,rfl⟩|⟨j,rfl,rfl⟩|⟨j,rfl,rfl⟩|⟨x,y,hk,rfl,rfl⟩
      · change j.val ≤ i.val at ih
        have hj : j ≠ i := fun h => hne (by rw [h])
        change j.val + 1 ≤ i.val
        omega
      · refine ⟨j,ih,0,.nil,?_⟩
        change ((m : ℝ)-j.val)*W+0 ≤ (ofLex l).1 + ((m : ℝ)-j.val)*W
        linarith
      · change j.val + 1 ≤ i.val
        by_contra hji
        obtain ⟨k,hki,b,r,hr⟩ := ih
        have hb : 0 ≤ b := r.nonneg (fun e he => hw _ (mem_filter.mp he).1)
        simp [C,toll] at hcost
        have hkj : k = j := by
          by_contra hk
          have hlt : k.val+1 ≤ j.val := by omega
          have hc : (k.val : ℝ) + 1 ≤ j.val := by exact_mod_cast hlt
          linarith only [mul_le_mul_of_nonneg_right hc hW.le,hcost,hr,hb,ha]
        subst k
        have hij : j = i := by omega
        subst j
        obtain ⟨d',q',rfl⟩ := r
        exact hn ⟨_,q',by linarith only [hcost,hr]⟩
      · obtain ⟨j,hj,b,r,hr⟩ := ih
        have hcore : (x,y) ∈ core K H := mem_filter.mpr ⟨hk,hh⟩
        refine ⟨j,hj,_,r.step hcore,?_⟩
        rw [← add_assoc]
        exact add_le_add_left hr _
  obtain ⟨d,q,hq⟩ := p
  have bad : m ≤ i.val := inv q hq
  exact (Nat.not_le_of_lt i.isLt) bad

variable [Fintype V]

omit [DecidableEq V] in
theorem bound (w : V × V → ℝ) (K : Arcs V) (hw : ∀ j ∈ K, 0 ≤ w j) :
    ∃ W : ℝ, 0 < W ∧ ∀ ⦃x y r⦄, Within Prod.mk K w x y r →
      ∃ b, Travel K w x y b ∧ b ≤ r ∧ b < W := by
  classical
  have aux (z : V × V) : ∃ b : ℝ, 0 ≤ b ∧
      ∀ r, Within Prod.mk K w z.1 z.2 r → Travel K w z.1 z.2 b ∧ b ≤ r := by
    by_cases h : ∃ a, Path K w z.1 z.2 a
    · obtain ⟨_,q⟩ := h
      obtain ⟨b,p,hp⟩ := shortest hw q
      exact ⟨_,project (p.nonneg hw),fun _ ⟨_,r,hr⟩ => ⟨⟨_,p,rfl⟩,(project (hp r)).trans hr⟩⟩
    exact ⟨0,le_rfl,fun _ ⟨a,p,_⟩ => (h ⟨a,p⟩).elim⟩
  choose b hb h using aux
  refine ⟨(∑ z, b z)+1,add_pos_of_nonneg_of_pos (sum_nonneg (fun z _ => hb z)) one_pos,?_⟩
  intro x y r hr
  have hh := h (x,y) r hr
  exact ⟨_,hh.1,hh.2,lt_add_of_le_of_pos
    (single_le_sum (f := b) (fun z _ => hb z) (mem_univ (x,y))) one_pos⟩

theorem transfer (K : Arcs V) (w : V × V → ℝ) (hw : ∀ j ∈ K, 0 ≤ w j) (P : Fin m → V × V) :
    ∃ C : Node m V × Node m V → ℝ, (∀ j ∈ network K P, 0 ≤ C j) ∧
    ∀ H, FT Prod.mk (network K P) H C {(src m V,dst m V)} 1 →
      DPsub K (core K H) w (univ.image P) := by
  obtain ⟨W,hW,hopt⟩ := bound w K hw
  refine ⟨toll m W w,nn hw hW,?_⟩
  intro H hft
  refine ⟨filter_subset _ _,?_⟩
  intro x y hxy r hr
  obtain ⟨i,_,hi⟩ := mem_image.mp hxy
  obtain ⟨b,p,hb,hbW⟩ := hopt hr
  have pi : Travel K w (P i).1 (P i).2 b := by rw [hi]; exact p
  have hh := (hft.2 (singleton_subset_iff.mpr (spine P K i i).1)
    (by simp) (mem_singleton_self _) (m*W+b)).mpr
  rw [sdiff_singleton_eq_erase,sdiff_singleton_eq_erase] at hh
  obtain ⟨d,q,hd⟩ := realize (W := W) i pi
  have h := extract hw hW hbW H hft.1 i (hh ⟨d,q,hd.le⟩)
  rw [hi] at h
  obtain ⟨a,q',ha⟩ := h
  exact ⟨_,q',ha.trans hb⟩

end Selector

open Selector

theorem hard (n : ℕ) (hn : 2 ≤ n) :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V), Fintype.card V = n ∧
      ∃ (G : Arcs V) (w : V × V → ℝ) (P : Fin n → V × V),
      (∀ i ∈ G, 0 ≤ w i) ∧ ∀ H, DPsub G H w (univ.image P) → DP n ≤ H.card := by
  classical
  have hd : 0 < DP n := lt_of_lt_of_le (by omega : 0 < n-1) (linear n (by omega))
  have bad : ¬Budget n (DP n - 1) := Nat.find_min (existsBudget n) (show DP n - 1 < DP n by omega)
  unfold Budget at bad
  push Not at bad
  obtain ⟨V,inst,hv,G,w,hw,P,hp,hbad⟩ := bad
  obtain ⟨U,hpu,_,hu⟩ := exists_subsuperset_card_eq (subset_univ P) hp
    (by simpa [hv] using Nat.le_mul_self n)
  let enum : U ≃ Fin n := Fintype.equivFinOfCardEq (by simpa using hu)
  let f := fun i => (enum.symm i).val
  have sub : P ⊆ univ.image f := by
    intro x hx
    exact mem_image.mpr ⟨enum ⟨x,hpu hx⟩,mem_univ _,by simp [f]⟩
  refine ⟨V,inst,inferInstance,hv,G,w,f,hw,?_⟩
  intro H h
  have := hbad H ⟨h.1,fun _ _ hxy => h.2 (sub hxy)⟩
  omega

/-- Lemma 4.6 with the scaling explicit. The graph uses 2n+1 vertices
and forces DP(n) edges, with no lower-bound instance premise. -/
theorem lemma46 (n : ℕ) (hn : 2 ≤ n) :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V), Fintype.card V = 2*n+1 ∧
    ∃ (G : Arcs V) (w : V × V → ℝ) (s t : V), (∀ i ∈ G, 0 ≤ w i) ∧ s ≠ t ∧
      ∀ H, FT Prod.mk G H w {(s,t)} 1 → DP n ≤ H.card := by
  classical
  obtain ⟨V,inst,de,hv,G,w,P,hw,h⟩ := hard n hn
  obtain ⟨C,hC,hc⟩ := transfer G w hw P
  refine ⟨Node n V,inferInstance,inferInstance,?_,network G P,C,src n V,dst n V,hC,?_,?_⟩
  · simp [Node,hv]; omega
  · intro he
    have := congrArg Fin.val (Sum.inl.inj he)
    simp at this
    omega
  · exact fun H hft => (h _ (hc H hft)).trans (core_card G H)
end VeryFaulty.Weighted.Directed
