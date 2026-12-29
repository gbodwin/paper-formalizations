import ShortcutComm.Paths

/-! Infinite bridge girth, Appendix A and [9, Lemma 40].
A chain uses distinct path labels by erasing each label as it is used.
In a DAG its successive strict advances cannot revisit a vertex. -/

namespace ShortcutComm.Paths
variable {V : Type} [DecidableEq V] {x y z : V} {p q : List V} {P : Family V} {k : ℕ}

inductive Chain : Family V → V → V → Prop where
  | stop (P : Family V) (x : V) : Chain P x x
  | cons {P : Family V} {p : List V} {x z y : V} (hp : p ∈ P)
    (step : Ahead (pathEdges p) x z) (rest : Chain (P.erase p) z y) : Chain P x y

def Free (P : Family V) : Prop :=
  ∀ p ∈ P, ∀ x y, Ahead (pathEdges p) x y → ¬Chain (P.erase p) x y

def NoDetour (P : Family V) : Prop :=
  ∀ p ∈ P, ∀ x ∈ p, ∀ y ∈ p, Reach (graph (P.erase p)) x y → x = y

omit [DecidableEq V] in
theorem on_path (e : Ahead (pathEdges p) x y) : x ∈ p ∧ y ∈ p := by
  obtain ⟨hn,k,w⟩ := e
  cases k with
  | zero => exact False.elim (hn w.zero_eq)
  | succ k =>
    obtain ⟨_,_,b⟩ := w.last
    cases w with
    | cons a => exact ⟨(endpoints a).1,(endpoints b).2⟩

theorem Chain.reach (h : Chain P x y) : Reach (graph P) x y := by
  induction h with
  | stop => exact .refl _
  | cons hp hs _ ih =>
    exact (hs.2.mono (path_le hp)).trans (ih.mono (graph_mono (Finset.erase_subset _ _)))

theorem NoDetour.free (h : NoDetour P) : Free P := by
  intro p hp a b e c
  exact e.1 (h p hp a (on_path e).1 b (on_path e).2 c.reach)

theorem after_last (p : List V) (w : Walk (graph P) x y k) :
    Reach (graph (P.erase p)) x y ∨
    ∃ z ∈ p, Reach (graph P) x z ∧ Reach (graph (P.erase p)) z y := by
  induction w with
  | nil => exact .inl (.refl _)
  | @cons x u y _ e _ ih =>
    rcases ih with a | ⟨z,hz,b,c⟩
    · obtain ⟨q,hq,he⟩ := graph_iff.mp e
      by_cases heq : q = p
      · subst q
        exact .inr ⟨u,(endpoints he).2,.edge e,a⟩
      · have e' := (graph_iff (P := P.erase p)).mpr ⟨q,Finset.mem_erase.mpr ⟨heq,hq⟩,he⟩
        exact .inl ((Reach.edge e').trans a)
    · exact .inr ⟨z,hz,(Reach.edge e).trans b,c⟩

theorem to_chain (hg : DAG (graph P)) (w : Reach (graph P) x y) : Chain P x y := by
  generalize hm : P.card = m
  induction m using Nat.strongRecOn generalizing P x with
  | ind m ih =>
    obtain ⟨_,a⟩ := w
    cases a with
    | nil => exact .stop _ _
    | @cons x u y _ e t =>
      obtain ⟨p,hp,hp'⟩ := graph_iff.mp e
      have small : (P.erase p).card < m := hm ▸ Finset.card_erase_lt_of_mem hp
      have gd := hg.mono (graph_mono (Finset.erase_subset p P))
      have ex : ∃ z ∈ p, Reach (graph P) u z ∧ Reach (graph (P.erase p)) z y := by
        rcases after_last p t with a | a
        · exact ⟨u,(endpoints hp').2,.refl _,a⟩
        · exact a
      obtain ⟨z,hz,hu,hv⟩ := ex
      have hn : x ≠ z := by intro he; subst z; exact hg e hu
      exact .cons hp ⟨hn,along hg hp (endpoints hp').1 hz ((Reach.edge e).trans hu)⟩
        (ih _ small gd hv rfl)

theorem Free.noDetour (h : Free P) (hg : DAG (graph P)) : NoDetour P := by
  intro p hp a ha b hb w
  by_contra hn
  have sub := graph_mono (Finset.erase_subset p P)
  exact h p hp a b ⟨hn,along hg hp ha hb (w.mono sub)⟩ (to_chain (hg.mono sub) w)

structure System (P : Family V) : Prop where
  dag : DAG (graph P)
  simple : ∀ p ∈ P, p.Nodup
  nonempty : ∀ p ∈ P, p ≠ []
  free : Free P

theorem System.noDetour (h : System P) : NoDetour P := h.free.noDetour h.dag

theorem System.disjoint (h : System P) (hp : p ∈ P) (hq : q ∈ P) (hne : p ≠ q) :
    Disjoint (Initial.links p) (Initial.links q) := by
  rw [Finset.disjoint_left]
  rintro ⟨a,b⟩ hab ha'
  have ep : rel (Initial.links p) a b := hab
  have eq : rel (Initial.links q) a b := ha'
  rw [Initial.links_eq] at ep eq
  have e := (graph_iff (P := P.erase p)).mpr ⟨q,Finset.mem_erase.mpr ⟨Ne.symm hne,hq⟩,eq⟩
  have he := h.noDetour p hp a (endpoints ep).1 b (endpoints ep).2 (.edge e)
  subst b
  exact h.dag (path_le hp _ _ ep) (.refl _)

def total (P : Family V) := ∑ p ∈ P, p.length

theorem System.card (h : System P) : (edges P).card + P.card = total P := by
  rw [edges,Finset.card_biUnion (fun p hp q hq hn => h.disjoint hp hq hn)]
  have h1 : P.card = ∑ _p ∈ P, 1 := by simp
  rw [h1]
  unfold total
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro p hp
  rw [links_count (h.simple p hp)]
  have := List.length_pos_iff.mpr (h.nonempty p hp)
  omega

end ShortcutComm.Paths
