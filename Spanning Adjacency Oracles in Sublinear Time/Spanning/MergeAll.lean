import Spanning.Migration

/-! Assemble the row enumeration, reassignment, and deletion from degree
groups. The scan count includes every left-list cell traversed by append. -/
namespace Spanning.Sampling
open Finset State
variable {V : Type} [DecidableEq V] [Fintype V]
  {s t : State V} {a : V → Row V} {b : ℕ} {e : V × V} {G : Graph V}

def activeRow (s : State V) (a : V → Row V) (b : ℕ) (x : V) : List V :=
  if s.active b x then (a (s.label x)).members else []

def removeList (s : State V) (a : V → Row V) (b : ℕ) (e : V × V) : List V :=
  activeRow s a b e.1 ++ activeRow s a b e.2

theorem Named.removeList_ok (ok : Named s a) (he : e ∈ successes G s b) :
    (removeList s a b e).Nodup ∧ (removeList s a b e).toFinset = leaving s b e := by
  obtain ⟨_,ne,_⟩ := mem_filter.mp he
  have nd : ∀ x, (activeRow s a b x).Nodup := by
    intro x
    unfold activeRow
    split
    · exact (ok x).1
    · simp
  have sub : ∀ x y, y ∈ activeRow s a b x → y ∈ (a (s.label x)).members := by
    intro x y
    unfold activeRow
    split <;> simp
  have eq : ∀ x, (activeRow s a b x).toFinset = if s.active b x then s.block x else ∅ := by
    intro x
    unfold activeRow
    split
    · exact (ok x).2.1
    · simp
  refine ⟨List.nodup_append.mpr ⟨nd _,nd _,?_⟩,by simp [removeList,leaving,eq]⟩
  intro x hx y hy same
  subst y
  exact ok.separate ne (sub _ _ hx) (sub _ _ hy)

theorem Represents.vertices_eq (r : Represents s t) (b : ℕ) :
    vertices s b = vertices t b := by
  ext x
  simp [vertices,r.active_eq]

theorem Represents.leaving_eq (r : Represents s t) (b : ℕ) (e : V × V) :
    leaving s b e = leaving t b e := by
  ext x
  simp only [leaving_iff,r.active_eq,r.labels]

def mergeAll (s : State V) (a : V → Row V) (index : Index V) (d : V → ℕ)
    (b : ℕ) (e : V × V) :=
  let moved := migration s a b e
  let xs := removeList s a b e
  let groups' := deleteRows index d xs
  (moved.1,moved.2.1,groups',moved.2.2 + xs.length + (activeRow s a b e.1).length)

theorem mergeAll_ok {index : Index V} {d : V → ℕ} (r : Represents s t)
    (ok : Named t a) (valid : Ok index (vertices t b) d) (he : e ∈ successes G s b) :
    let z := mergeAll t a index d b e
    Represents (s.merge e) z.1 ∧ Named z.1 z.2.1 ∧
      Ok z.2.2.1 (vertices z.1 b) d ∧
      z.2.2.2 ≤ 4*(leaving s b e).card := by
  have h := r.move he
  obtain ⟨eq,names,writes⟩ := ok.migrate h
  obtain ⟨unique,all⟩ := ok.removeList_ok h
  have rep : Represents (s.merge e) (migration t a b e).1 := by
    rw [eq]
    exact r.physical_step _ _
  refine ⟨rep,names,?_,?_⟩
  · dsimp only [mergeAll]
    rw [← rep.vertices_eq]
    rw [← r.vertices_eq] at valid
    exact valid.maintain he _ unique (all.trans (r.leaving_eq b e).symm)
  · have len : (removeList t a b e).length = (leaving t b e).card := by
      rw [← all,List.toFinset_card_of_nodup unique]
    have left : (activeRow t a b e.1).length ≤ (removeList t a b e).length := by
      simp [removeList]
    dsimp only [mergeAll]
    rw [r.leaving_eq]
    omega

end Spanning.Sampling
