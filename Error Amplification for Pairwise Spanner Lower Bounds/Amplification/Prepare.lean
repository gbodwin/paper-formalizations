import Amplification.Minimal
import Amplification.Matching
import Amplification.Params
import Amplification.Clique
import Amplification.Double
import Amplification.Leaves

open SimpleGraph Finset
namespace Amplification
open scoped Classical
noncomputable section
variable {V : Type} {G : SimpleGraph V}

structure Raw (G : SimpleGraph V) (S : Type) (j r b : ℕ) where
  parent : S → V
  left : Fin j → Fin r → S
  right : Fin j → Fin r → S
  separate : ∀ i a, left i a ≠ right i a
  injL : ∀ i, Function.Injective (left i)
  injR : ∀ i, Function.Injective (right i)
  edge : Fin j × Fin r × Fin b ↪ Sym2 V
  owned : ∀ i a z, Requires G (parent (left i a)) (parent (right i a)) (edge (i,a,z))

namespace Raw
open Sum
variable {S : Type} [Fintype S] {j r b : ℕ} (D : Raw G S j r b)
def ports (T : Finset V) (S : Type) [Fintype S] : Finset ((V ⊕ S) × Fin 2) :=
  (T.image inl ∪ univ.image inr) ×ˢ univ

def graph := Double.graph (Leaves.graph G D.parent)
def l (i : Fin j) (a : Fin r) : V ⊕ S := inr (D.left i a)
def d (i : Fin j) (a : Fin r) : V ⊕ S := inr (D.right i a)
def lifted (p : Fin j × Fin r × Fin b) :=
  Sym2.map (Double.tag (Leaves.graph G D.parent) (D.d p.1 p.2.1))
    (Sym2.map inl (D.edge p))

def blocks (T : Finset V) : Blocks D.graph (ports T S) (Fin j) (Fin r) (Fin b) where
  src i a := ⟨Double.tag (Leaves.graph G D.parent) (D.d i a) (D.l i a),
    by simp [ports,Double.tag,l]⟩
  dst i a := ⟨(D.d i a,0), by simp [ports,d]⟩
  left i _ _ h := D.injL i (inr.inj (congrArg (fun x => x.val.1) h))
  right i _ _ h := D.injR i (inr.inj (congrArg (fun x => x.val.1) h))
  edge := ⟨D.lifted,by
    intro p q h
    have he := congrArg (Sym2.map Prod.fst) h
    unfold lifted at he
    rw [Double.recover,Double.recover] at he
    exact D.edge.injective (Sym2.map.injective inl_injective he)⟩
  forced i a z := (Double.required (Leaves.required (D.separate i a) (D.owned i a z)).1).1

lemma ports_card (T : Finset V) (S : Type) [Fintype S] :
    T.card ≤ (ports T S).card ∧ (ports T S).card ≤ 2*(T.card + Fintype.card S) := by
  unfold ports
  rw [card_product,card_univ,Fintype.card_fin]
  have ub := card_union_le (T.image (inl : V → V ⊕ S)) (univ.image inr)
  have lb := card_le_card (subset_union_left (s₁ := T.image (inl : V → V ⊕ S))
    (s₂ := univ.image inr))
  rw [card_image_of_injective _ inl_injective,card_image_of_injective _ inr_injective,card_univ] at ub
  rw [card_image_of_injective _ inl_injective] at lb
  omega
end Raw

open Partition
variable [Fintype V] {P : Finset (V × V)}

omit [Fintype V] in
lemma terminal_bounds (P : Finset (V × V)) :
    (terminals P).card ≤ 2*P.card ∧ P.card ≤ (terminals P).card^2 := by
  constructor
  · exact (card_union_le ..).trans ((Nat.add_le_add card_image_le card_image_le).trans_eq
      (two_mul _).symm)
  · rw [sq,← card_product]
    exact card_le_card fun p hp => mem_product.mpr
      ⟨mem_union_left _ (mem_image_of_mem _ hp),mem_union_right _ (mem_image_of_mem _ hp)⟩

lemma allocate (h : Essential G P) (ht : 0 < (terminals P).card)
    (hm : (terminals P).card ≤ 2*G.edgeFinset.card) :
    ∃ (S : Type) (_inst : Fintype S) (j r b c : ℕ),
      Fintype.card S ≤ 4*(terminals P).card ∧
      Sizes G.edgeFinset.card P.card (terminals P).card b c j r ∧ Nonempty (Raw G S j r b) := by
  let T := terminals P
  have ex (e : G.edgeFinset) : ∃ p : P, Requires G p.val.1 p.val.2 e.val := by
    obtain ⟨p,hp,he⟩ := h e.val (mem_edgeFinset.mp e.property)
    exact ⟨⟨p,hp⟩,he⟩
  choose f hf using ex
  obtain ⟨b,j,r,sz⟩ := sizes f T.card ht (by simpa only [Fintype.card_coe] using hm)
    (by simpa only [Fintype.card_coe] using (terminal_bounds P).1)
  let C := Bin f b
  let L (i : C) : T := ⟨i.1.val.1,mem_union_left _ (mem_image_of_mem _ i.1.property)⟩
  let R (i : C) : T := ⟨i.1.val.2,mem_union_right _ (mem_image_of_mem _ i.1.property)⟩
  have slots (F : C → T) : Fintype.card (Slot F j) ≤ 2*T.card := by
    have hbin := (bin_le F j).trans sz.enough
    have := Nat.le_of_mul_le_mul_right hbin sz.jobs
    rw [slot_card,Fintype.card_coe]
    omega
  let S := Slot L j ⊕ Slot R j
  have hpos : 0 < Fintype.card C := (Nat.mul_pos sz.jobs sz.rows).trans_le
    ((Nat.le_add_right ..).trans sz.budget)
  have sb (F : C → T) : Bounded (slot F j) j := by
    intro y
    convert slot_bounded F j sz.jobs y using 1
    apply congrArg Finset.card; ext; simp
  obtain ⟨m,hL,hR⟩ := packing (slot L j) (slot R j) (sb L) (sb R) sz.budget hpos
  let key (p : Fin j × Fin r × Fin b) := (m (p.1,p.2.1),p.2.2)
  have keyinj : Function.Injective key := by
    rintro ⟨i,a,z⟩ ⟨i',a',z'⟩ he
    have hia : (i,a) = (i',a') := m.injective (congrArg Prod.fst he)
    have hz : z = z' := congrArg Prod.snd he
    simp_all only [Prod.mk.injEq]
  refine ⟨S,inferInstance,j,r,b,Fintype.card C,?_,?_,⟨?_⟩⟩
  · rw [Fintype.card_sum]
    exact (Nat.add_le_add (slots L) (slots R)).trans (by unfold T; omega)
  · simpa only [Fintype.card_coe] using sz
  refine {
    parent := Sum.elim (fun x => x.1.val) (fun x => x.1.val)
    left := fun i a => Sum.inl (slot L j (m (i,a)))
    right := fun i a => Sum.inr (slot R j (m (i,a)))
    separate := fun _ _ => by simp
    injL := fun i _ _ eq => hL i (Sum.inl.inj eq)
    injR := fun i _ _ eq => hR i (Sum.inr.inj eq)
    edge := ⟨fun p => (unpack f b (key p)).val,Subtype.val_injective.comp
      ((unpack_inj f b).comp keyinj)⟩
    owned := ?_ }
  intro i a z
  have he := hf (unpack f b (m (i,a),z))
  rw [owns f b] at he
  exact he
end
end Amplification
