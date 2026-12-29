import Spanning.Stars

/-! Build the regular-case dictionaries and edge records, taking the selected
centers and the ordered oriented sample stream as inputs. -/
namespace Spanning
open Finset
variable {V : Type} [DecidableEq V] {G : Graph V}

inductive Mode where
| three
| five

namespace Mode
def key (m : Mode) (c : V → V) (x y : V) : V × V :=
  match m with
  | three => (x,c y)
  | five => (c x,c y)

def seen (m : Mode) (D : Graph V) (k : V × V) : Bool :=
  match m with
  | three => decide (k ∈ D)
  | five => decide (k ∈ D ∨ k.swap ∈ D)

theorem fresh (m : Mode) (D : Graph V) (k : V × V) (h : m.seen D k ≠ true) :
    k ∉ D := by
  cases m <;> simp [seen] at h
  · exact h
  · exact h.1

end Mode

def spokes (G : Graph V) (c : V → V) :=
  G.filter fun e => c e.1 = e.2 ∨ c e.2 = e.1

/-- Both dictionary and stored edges use canonical pairs from the input
where appropriate. Input samples, on the other hand, are oriented. -/
structure Records (V : Type) where
  edges : Graph V
  dict : Graph V

def chooseDir (G : Graph V) (x y : V) := if (x,y) ∈ G then (x,y) else (y,x)

def record (G : Graph V) (m : Mode) (c : V → V) (r : Records V) (e : V × V) : Records V :=
  let k := m.key c e.1 e.2
  if c e.1 = c e.2 ∨ m.seen r.dict k = true then r
  else ⟨insert (chooseDir G e.1 e.2) r.edges, insert k r.dict⟩

structure Coherent (G : Graph V) (m : Mode) (c : V → V) (r : Records V) : Prop where
  sub : r.edges ⊆ G
  kept : spokes G c ⊆ r.edges
  sound : ∀ k ∈ r.dict, ∃ x y, m.key c x y = k ∧ Link r.edges x y
  count : r.edges.card ≤ (spokes G c).card + r.dict.card

variable {c : V → V} {m : Mode} {r : Records V}

theorem Coherent.step (h : Coherent G m c r) {e : V × V} (l : Link G e.1 e.2) :
    Coherent G m c (record G m c r e) := by
  unfold record
  dsimp only
  split
  · exact h
  · rename_i test
    have hg : chooseDir G e.1 e.2 ∈ G := by
      unfold chooseDir
      split
      · assumption
      · exact l.resolve_left (by assumption)
    refine ⟨insert_subset hg h.sub,Subset.trans h.kept (subset_insert _ _),?_,?_⟩
    · intro k hk
      rcases mem_insert.mp hk with eq | ho
      · refine ⟨e.1,e.2,eq.symm,?_⟩
        unfold chooseDir
        split
        · exact Or.inl (mem_insert_self _ _)
        · exact Or.inr (mem_insert_self _ _)
      · obtain ⟨x,y,eq,hl⟩ := h.sound _ ho
        exact ⟨x,y,eq,hl.imp (mem_insert_of_mem) (mem_insert_of_mem)⟩
    · have new := m.fresh r.dict (m.key c e.1 e.2) (fun a => test (.inr a))
      simp only [card_insert_of_notMem new]
      apply le_trans (card_insert_le _ _)
      have := h.count
      omega

theorem Coherent.fold (h : Coherent G m c r) (es : List (V × V))
    (ok : ∀ e ∈ es, Link G e.1 e.2) :
    Coherent G m c (es.foldl (record G m c) r) := by
  induction es generalizing r with
  | nil => exact h
  | cons e es ih =>
    exact ih (h.step (ok e (List.mem_cons_self ..))) (fun f hf => ok f (List.mem_cons_of_mem _ hf))

def build (G : Graph V) (m : Mode) (c : V → V) (es : List (V × V)) :=
  es.foldl (record G m c) ⟨spokes G c,∅⟩

theorem build_ok (G : Graph V) (m : Mode) (c : V → V) (es : List (V × V))
    (ok : ∀ e ∈ es, Link G e.1 e.2) : Coherent G m c (build G m c es) := by
  have init : Coherent G m c ⟨spokes G c,∅⟩ :=
    ⟨filter_subset _ _,Subset.rfl,by simp,by simp⟩
  exact init.fold es ok

def Covered (G : Graph V) (c : V → V) := ∀ v, v = c v ∨ Link G v (c v)

def Coherent.stars (h : Coherent G m c r) (all : Covered G c) : Stars G where
  center := c
  saved := r.edges
  sub := h.sub
  spoke := by
    intro v
    rcases all v with eq|e|e
    · exact Or.inl eq
    · exact .inr (.inl (h.kept (mem_filter.mpr ⟨e,.inl rfl⟩)))
    · exact .inr (.inr (h.kept (mem_filter.mpr ⟨e,.inr rfl⟩)))

theorem regular_three (all : Covered G c) (es : List (V × V))
    (ok : ∀ e ∈ es, Link G e.1 e.2) :
    Spanner G (((build_ok G .three c es ok).stars all).query3
      (build G .three c es).dict) 3 := by
  apply Stars.claim_4_2
  intro u d hd
  obtain ⟨x,y,eq,l⟩ := (build_ok G .three c es ok).sound _ hd
  change (x,c y) = (u,d) at eq
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
  exact ⟨y,rfl,l⟩

theorem regular_five (all : Covered G c) (es : List (V × V))
    (ok : ∀ e ∈ es, Link G e.1 e.2) :
    Spanner G (((build_ok G .five c es ok).stars all).query5
      (build G .five c es).dict) 5 := by
  apply Stars.lemma_5_1
  intro u d hd
  obtain ⟨x,y,eq,l⟩ := (build_ok G .five c es ok).sound _ hd
  change (c x,c y) = (u,d) at eq
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
  exact ⟨x,y,rfl,rfl,l⟩

end Spanning
