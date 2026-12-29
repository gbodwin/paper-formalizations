import PolynomialVFT.Network
noncomputable section
namespace PolynomialVFT
open SimpleGraph Finset VFTSpanners
open scoped ENNReal
attribute [local instance] Classical.propDecidable
variable {V : Type} [DecidableEq V]

/-- External contract for Theorem 4.1. Costs are cumulative and normalized.
Valid states represent the indicated graph. Potential may prepay later
insertions. Read-only queries cost one unit each, charged by the caller. -/
structure Oracle (V : Type) [DecidableEq V] where
  State : Type
  init : Finset (Node V) → State
  push : State → Arc V → State
  ask : State → Node V → Node V → Bool
  valid : State → Finset (Node V) → Finset (Arc V) → Prop
  paid : State → ℕ
  bank : State → ℕ
  initial : ∀ U, valid (init U) U ∅ ∧ paid (init U) + bank (init U) ≤ U.card^2
  insertion : ∀ z U A a, valid z U A → a ∈ U ×ˢ U → valid (push z a) U (insert a A) ∧
    paid z ≤ paid (push z a) ∧
    paid (push z a) + bank (push z a) ≤ paid z + bank z + U.card
  answer : ∀ z U A x y, valid z U A → x ∈ U → y ∈ U →
    (ask z x y = true ↔ connected A x y)

namespace Oracle
variable (o : Oracle V)
def charge (z : o.State) := o.paid z + o.bank z

def addBatch (z : o.State) (L : List (Arc V)) := L.foldl o.push z

theorem batch {z : o.State} {U : Finset (Node V)} {A : Finset (Arc V)}
    (hz : o.valid z U A) (B : Finset (Arc V)) (hb : B ⊆ U ×ˢ U) :
    o.valid (o.addBatch z B.toList) U (A ∪ B) ∧
    o.charge (o.addBatch z B.toList) ≤ o.charge z + U.card * B.card := by
  have aux (L : List (Arc V)) (hl : L.toFinset ⊆ U ×ˢ U) :
      o.valid (o.addBatch z L) U (A ∪ L.toFinset) ∧
      o.charge (o.addBatch z L) ≤ o.charge z + U.card * L.length := by
    induction L generalizing z A with
    | nil => simpa [addBatch]
    | cons a L ih =>
      rw [List.toFinset_cons,insert_subset_iff] at hl
      obtain ⟨hv,_,hc⟩ := o.insertion z U A a hz hl.1
      obtain ⟨hv',hc'⟩ := ih hv hl.2
      rw [List.toFinset_cons,union_insert,← insert_union,List.length_cons]
      refine ⟨hv',?_⟩
      exact hc'.trans (by unfold charge; nlinarith)
  simpa using aux B.toList (by simpa)

def start (S : Finset V) (t : ℕ) := o.addBatch (o.init (nodes S t)) (vertical S t).toList

def update (S : Finset V) (t : ℕ) (z : o.State) (e : Sym2 V) :=
  o.addBatch z (additions S t e).toList

theorem starts (S : Finset V) {k : ℕ} (hk : 1 ≤ k) :
    o.valid (o.start S (2*k-1)) (nodes S (2*k-1)) (arcs S (2*k-1) ∅) ∧
    o.charge (o.start S (2*k-1)) ≤ 8*k^2*S.card^2 := by
  let t := 2*k-1
  have hh : vertical S t ⊆ nodes S t ×ˢ nodes S t := network_start S t ▸ all_inside S t ∅
  obtain ⟨hv,hc⟩ := o.initial (nodes S t)
  obtain ⟨ha,hb⟩ := o.batch hv (vertical S t) hh
  rw [empty_union] at ha
  refine ⟨by rw [network_start]; exact ha,hb.trans ?_⟩
  have hl : (vertical S t).card ≤ (nodes S t).card := by
    apply le_trans card_image_le
    simp [nodes]
    exact Nat.mul_le_mul_left _ (by omega)
  have hn : (nodes S t).card = S.card*(2*k) := by
    simp [nodes,show t+1 = 2*k by unfold t; omega]
  unfold charge
  apply le_trans (Nat.add_le_add hc (Nat.mul_le_mul_left _ hl))
  rw [hn]
  exact le_of_eq (by ring)

theorem updates {z : o.State} (S : Finset V) (E : Labels V) (e : Sym2 V)
    {k : ℕ} (hk : 1 ≤ k) (h : o.valid z (nodes S (2*k-1)) (arcs S (2*k-1) E)) :
    o.valid (o.update S (2*k-1) z e) (nodes S (2*k-1)) (arcs S (2*k-1) (insert e E)) ∧
    o.charge (o.update S (2*k-1) z e) ≤ o.charge z +
      8*k^2*(if e.toFinset ⊆ S then S.card else 0) := by
  let t := 2*k-1
  have hh := all_inside S t (insert e E)
  rw [network_push,union_subset_iff] at hh
  obtain ⟨ha,hb⟩ := o.batch h _ hh.2
  rw [← network_push] at ha
  refine ⟨ha,hb.trans (Nat.add_le_add_left ?_ _)⟩
  have hn : (nodes S t).card = S.card*(2*k) := by
    simp [nodes,show t+1 = 2*k by unfold t; omega]
  rw [hn]
  apply le_trans (Nat.mul_le_mul_left _ (additions_size S t e))
  split
  · have ht : t ≤ 2*k := Nat.sub_le _ _
    apply le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ ht))
    exact le_of_eq (by ring)
  · simp
end Oracle
end PolynomialVFT
