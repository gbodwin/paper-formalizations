import ShortcutComm.Poll
import ShortcutComm.PathBFS

/-! The SCC stack invariants I1 and I2. Finish times strictly decrease
on every edge between distinct finished representatives. -/

namespace ShortcutComm.SCC
noncomputable section

structure State (V : Type) where
  rep : V → V
  live : Finset V
  time : V → ℕ

variable {V : Type} {x y z : V} {s : State V} {p q : List V} {G : Graph V}

structure OK (G : Graph V) (s : State V) (p : List V) : Prop where
  repr : Represents G s.rep
  active : ∀ x ∈ s.live, s.rep x = x
  stack : ∀ x ∈ p, x ∈ s.live
  simple : p.Nodup
  chain : pathEdges p ≤ rev (cond s.rep G)
  closed : ∀ u v, G u v → s.rep u ∉ s.live →
    s.rep v ∉ s.live ∧ (s.rep u = s.rep v ∨ s.time (s.rep v) < s.time (s.rep u))

def potential (s : State V) (p : List V) := 2 * s.live.card - p.length

theorem OK.finish (h : OK G s p) (he : s.live = ∅) : Partition G s.rep := by
  refine ⟨h.repr,dag_of_rank (r := s.time) ?_⟩
  rintro a b ⟨hn,u,v,e,rfl,rfl⟩
  exact (h.closed u v e (by simp [he])).2.resolve_left hn

theorem OK.path (h : OK G s (x :: p)) (hy : y ∈ p) : Reach G y x :=
  ((pathEdges_reach x hy).mono h.chain).reverse.lift h.repr.sound

theorem OK.tail (h : OK G s (x :: p)) : OK G s p where
  repr := h.repr
  active := h.active
  stack := fun _ hm => h.stack _ (List.mem_cons_of_mem _ hm)
  simple := (List.nodup_cons.mp h.simple).2
  chain := le_trans (pathEdges_cons x p) h.chain
  closed := h.closed

theorem OK.order (h : OK G s p) : p.Pairwise (fun a b => Reach G b a) := by
  induction p with
  | nil => simp
  | cons x p ih => exact List.pairwise_cons.mpr ⟨fun _ => h.path,ih h.tail⟩

variable [DecidableEq V]

theorem OK.length_le (h : OK G s p) : p.length ≤ s.live.card := by
  rw [← List.toFinset_card_of_nodup h.simple]
  exact Finset.card_le_card (fun a ha => h.stack a (List.mem_toFinset.mp ha))

theorem OK.push (h : OK G s p) (hy : y ∈ s.live) (hn : y ∉ p)
    (he : ∀ x q, p = x :: q → cond s.rep G x y) :
    OK G s (y :: p) ∧ potential s (y :: p) < potential s p := by
  refine ⟨⟨h.repr,h.active,?_,List.nodup_cons.mpr ⟨hn,h.simple⟩,?_,h.closed⟩,?_⟩
  · intro a ha
    rcases List.mem_cons.mp ha with rfl | hm
    · exact hy
    · exact h.stack _ hm
  · rintro a b ⟨u,v,hu⟩
    cases u with
    | nil =>
      simp only [List.nil_append,List.cons.injEq] at hu
      obtain ⟨rfl,hp⟩ := hu
      exact he b v hp
    | cons z u => exact h.chain _ _ ⟨u,v,(List.cons.inj hu).2⟩
  · have hm : p.length + 1 ≤ s.live.card := by
      rw [← List.toFinset_card_of_nodup h.simple,← Finset.card_insert_of_notMem
        (show y ∉ p.toFinset by simpa using hn)]
      exact Finset.card_le_card (Finset.insert_subset hy
        (fun a ha => h.stack a (List.mem_toFinset.mp ha)))
    unfold potential
    rw [List.length_cons]
    omega

variable [Fintype V]

def pop (s : State V) (x : V) : State V :=
  ⟨s.rep,s.live.erase x,fun y => if y = x then Finset.univ.sup s.time + 1 else s.time y⟩

theorem OK.pop (h : OK G s (x :: p)) (he : NoExit G s.rep s.live x) :
    OK G (SCC.pop s x) p ∧ potential (SCC.pop s x) p < potential s (x :: p) := by
  have hx := h.stack x List.mem_cons_self
  have hn := (List.nodup_cons.mp h.simple).1
  refine ⟨⟨h.repr,fun _ ha => h.active _ (Finset.mem_erase.mp ha).2,?_,
    h.tail.simple,h.tail.chain,?_⟩,?_⟩
  · intro a ha
    exact Finset.mem_erase.mpr ⟨fun e => hn (e ▸ ha),h.tail.stack a ha⟩
  · intro u v e hu
    simp only [SCC.pop,Finset.mem_erase] at hu ⊢
    by_cases hux : s.rep u = x
    · by_cases hvx : s.rep v = x
      · simp [hux,hvx]
      · have hv : s.rep v ∉ s.live :=
          fun h' => he _ h' ⟨Ne.symm hvx,u,v,e,hux,rfl⟩
        have ht : s.time (s.rep v) ≤ Finset.univ.sup s.time :=
          Finset.le_sup (Finset.mem_univ _)
        exact ⟨fun h' => hv h'.2,.inr (by simp [hux,hvx]; omega)⟩
    · obtain ⟨hv,ht⟩ := h.closed u v e (fun hu' => hu ⟨hux,hu'⟩)
      have hvx : s.rep v ≠ x := fun e' => hv (e'.symm ▸ hx)
      exact ⟨fun h' => hv h'.2, by simpa [hux,hvx] using ht⟩
  · have hl := h.length_le
    simp only [potential,SCC.pop,Finset.card_erase_of_mem hx,List.length_cons] at hl ⊢
    omega

def start (V : Type) [Fintype V] : State V := ⟨id,Finset.univ,fun _ => 0⟩

omit [DecidableEq V] in
theorem start_ok (G : Graph V) : OK G (start V) [] := by
  refine ⟨⟨fun _ => rfl,fun _ => .refl _,fun _ => .refl _⟩,fun _ _ => rfl,by simp,
    by simp,?_,by simp [start]⟩
  rintro a b ⟨u,v,hu⟩
  simp at hu

end
end ShortcutComm.SCC
