import Witness
import Notes.Regularity

namespace Certified
open Notes Sketch Finset
variable {n : ℕ}
abbrev V (n : ℕ) := Fin n
abbrev EdgeList (n : ℕ) := Finset (V n × V n)

/-- Undirected support. Repeated orientations are harmless and loops are ignored. -/
def edge (E : EdgeList n) (x y : V n) : Bool :=
  decide (x ≠ y ∧ ((x,y) ∈ E ∨ (y,x) ∈ E))

def graph (E : EdgeList n) : SimpleGraph (V n) where
  Adj x y := edge E x y
  symm := ⟨by
    intro x y h
    simp only [edge,decide_eq_true_eq] at h ⊢
    exact ⟨Ne.symm h.1,h.2.symm⟩⟩
  loopless := ⟨by intro x; simp [edge]⟩

def matrix (E : EdgeList n) : Q n n := Matrix.of fun x y => if edge E x y then 1 else 0

@[simp] theorem embed_matrix (E : EdgeList n) : embed (matrix E) = adj (graph E) := by
  ext x y
  classical
  rw [adj,SimpleGraph.adjMatrix_apply]
  simp [matrix,embed,graph,apply_ite Rat.cast]
  split <;> simp_all

def bits (D : Q n n) (x : V n) : Bool × Bool :=
  (decide (∃ y, D x y ≠ 0),decide (∃ y, D y x ≠ 0))

def code (L : List (Q n n)) (x : V n) (i : Fin L.length) := bits (L.get i) x

def cell (L : List (Q n n)) (i : Fin L.length → Bool × Bool) : Finset (V n) :=
  univ.filter fun x => code L x = i

def cells (L : List (Q n n)) : Parts (V n) := (univ.image (code L)).image (cell L)

theorem cells_card (L : List (Q n n)) : (cells L).card ≤ 4^L.length := by
  refine card_image_le.trans ((card_le_univ (univ.image (code L))).trans ?_)
  simp

theorem realized {L : List (Q n n)} {U : Finset (V n)} (h : U ∈ cells L) :
    ∃ x, U = cell L (code L x) := by
  obtain ⟨i,hi,rfl⟩ := mem_image.mp h
  obtain ⟨x,_,rfl⟩ := mem_image.mp hi
  exact ⟨x,rfl⟩

theorem same_code {L : List (Q n n)} {U : Finset (V n)} (h : U ∈ cells L)
    {x y : V n} (hx : x ∈ U) (hy : y ∈ U) : code L x = code L y := by
  obtain ⟨z,rfl⟩ := realized h
  exact (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm

theorem cells_partition (L : List (Q n n)) : Partition (cells L) := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro U hu W hw ne
    obtain ⟨x,rfl⟩ := realized hu
    obtain ⟨y,rfl⟩ := realized hw
    exact disjoint_left.mpr fun _ hx hy =>
      ne (congrArg (cell L) ((mem_filter.mp hx).2.symm.trans (mem_filter.mp hy).2))
  · intro U hu
    obtain ⟨x,rfl⟩ := realized hu
    exact ⟨x,by simp [cell]⟩
  · intro x
    exact ⟨_,mem_image_of_mem (cell L) (mem_image_of_mem (code L) (mem_univ x)),by simp [cell]⟩

theorem cells_iff (L : List (Q n n)) (x y : V n) :
    (∃ U ∈ cells L, x ∈ U ∧ y ∈ U) ↔ ∀ D ∈ L, bits D x = bits D y := by
  constructor
  · rintro ⟨U,h,hx,hy⟩ D hd
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hd
    exact congrFun (same_code h hx hy) i
  · intro h
    have he : code L x = code L y := funext fun i => h _ (List.get_mem L i)
    exact ⟨_,mem_image_of_mem (cell L) (mem_image_of_mem (code L) (mem_univ x)),
      by simp [cell],by simp [cell,he]⟩

theorem rect_entry {D : Q n n} (hd : D ∈ rects n n) (x y : V n) :
    D x y = if (bits D x).1 ∧ (bits D y).2 then 1 else 0 := by
  obtain ⟨S,T,rfl⟩ := mem_rects.mp hd
  have h : ((bits (qbox S T) x).1 ∧ (bits (qbox S T) y).2) ↔ (x ∈ S ∧ y ∈ T) := by
    constructor
    · rintro ⟨h1,h2⟩
      obtain ⟨a,ha⟩ := of_decide_eq_true h1
      obtain ⟨b,hb⟩ := of_decide_eq_true h2
      simp [qbox] at ha hb
      exact ⟨ha.1,hb.2⟩
    · rintro ⟨hx,hy⟩
      exact ⟨decide_eq_true ⟨y,by simp [qbox,hx,hy]⟩,decide_eq_true ⟨x,by simp [qbox,hx,hy]⟩⟩
  rw [if_congr h rfl rfl]
  rfl

def blockSpace (L : List (Q n n)) : Submodule ℝ (R n n) where
  carrier := {B | Compatible B (code L)}
  zero_mem' := fun _ _ _ _ _ _ => rfl
  add_mem' := by
    intro a b ha hb x y u v hx hy
    simp only [Matrix.add_apply,ha x y u v hx hy,hb x y u v hx hy]
  smul_mem' := by
    intro r a ha x y u v hx hy
    simp only [Matrix.smul_apply,ha x y u v hx hy]

theorem compatible {L : List (Q n n)} {B : Q n n} {k : ℕ} (hc : Carries k B L) :
    Compatible (embed B) (code L) := by
  apply hc.2.2 (blockSpace L)
  intro M hm x y u v hx hy
  have hd := hc.2.1 M hm
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hm
  have h1 : bits (L.get i) x = bits (L.get i) u := congrFun hx i
  have h2 : bits (L.get i) y = bits (L.get i) v := congrFun hy i
  simp only [embed,Matrix.of_apply,rect_entry hd,h1,h2]

def coeff (B : Q n n) (p : Pair (V n)) : ℚ :=
  if h : p.1.Nonempty ∧ p.2.Nonempty then B (p.1.min' h.1) (p.2.min' h.2) else 0

theorem constant {L : List (Q n n)} {B : Q n n} {k : ℕ} (hc : Carries k B L) :
    OnBlocks (embed B) (cells L) (fun p => (coeff B p : ℝ)) := by
  intro U hu W hw x hx y hy
  have hn : U.Nonempty ∧ W.Nonempty := ⟨⟨x,hx⟩,⟨y,hy⟩⟩
  simp only [coeff,dite_eq_left hn]
  exact compatible hc x y _ _ (same_code hu hx (min'_mem U hn.1))
    (same_code hw hy (min'_mem W hn.2))
end Certified
