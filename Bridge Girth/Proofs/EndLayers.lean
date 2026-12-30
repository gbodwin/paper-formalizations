import BackExample
set_option autoImplicit false
namespace Bridge.Clean.Hop.Interior
open Dye Core
variable {P V : Type} {s t a b : Rows P V} {E F : Edge P V} {A : P → P → Prop}
  {ps : List P} {vs : List V} {n p H k L B T h d : Nat}
  {f : V → Nat} {r q : P} {x y z : V}


def rev (E : Edge P V) : Edge P V := fun r x y => E r y x

noncomputable def depth (E : Edge P V) (s : Rows P V) (z : P × V) :=
  count s (fun w => along E w z)

def near (E : Edge P V) (s : Rows P V) (x : V) (h : Nat) (z : P × V) :=
  z.2=x ∧ depth E s z < h

def before (E : Edge P V) (f : V → Nat) (z w : P × V) :=
  along E w z ∧ f w.2 ≤ f z.2

structure Bill (E : Edge P V) (s a : Rows P V) (h : Nat) (f : V → Nat) : Prop where
  nd : a.Nodup
  inside : a ⊆ s
  low : ∀ z ∈ a, count a (before E f z) < h

theorem inherit (c : Bill E t a h f) (u : t.Sublist s) : Bill E s a h f :=
  ⟨c.nd,List.Subset.trans c.inside u.subset,c.low⟩

theorem descend (O : Orders E) {u v : P × V}
    (m : u ∈ a) (e : along E u v) (le : f u.2 ≤ f v.2) :
    count a (before E f u) < count a (before E f v) := by
  apply strict _ m (fun b => O.irr b.1.2) ⟨e,le⟩
  intro w _ j
  have p : E w.1 u.2 v.2 := j.1.1.symm ▸ e.2
  exact ⟨⟨j.1.1.trans e.1,O.trans j.1.2 p⟩,Nat.le_trans j.2 le⟩

theorem addFront (nd : s.Nodup) (c : Bill E (select s (fun z => z.2≠x)) a h f)
    (hi : ∀ y, f y < n) :
    Bill E s (select s (near E s x h) ++ a) h (paint f x n) := by
  let l := select s (near E s x h)
  have rest : ∀ z ∈ a, z.2 ≠ x := fun _ m => (sel.mp (c.inside m)).2
  have no : ∀ z ∈ l, z.2=x := fun _ m => (sel.mp m).2.1
  have both : (l++a).Nodup := List.nodup_append.mpr
    ⟨sub.nodup nd,c.nd,fun z m u p e => rest _ p (e ▸ no _ m)⟩
  have sub' : l++a ⊆ s := List.append_subset.mpr
    ⟨sub.subset,List.Subset.trans c.inside sub.subset⟩
  refine ⟨both,sub',?_⟩
  intro z mz
  rcases List.mem_append.mp mz with m|m
  · apply Nat.lt_of_le_of_lt _ (sel.mp m).2.2
    apply (sub.nodup both).length_le_of_subset
    intro w j; exact sel.mpr ⟨sub' (sel.mp j).1,(sel.mp j).2.1⟩
  apply Nat.lt_of_le_of_lt _ (c.low _ m)
  apply (sub.nodup both).length_le_of_subset
  intro w j
  obtain ⟨mw,p,g⟩ := sel.mp j
  rw [away _ _ (rest _ m)] at g
  rcases List.mem_append.mp mw with ml|ma
  · rw [no _ ml,same] at g
    exact False.elim (Nat.not_lt.mpr g (hi _))
  rw [away _ _ (rest _ ma)] at g
  exact sel.mpr ⟨ma,p,g⟩

end Bridge.Clean.Hop.Interior
