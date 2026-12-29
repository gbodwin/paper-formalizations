import ShortcutComm.Initial

/-! Appendix B.2, the invariant of Lemma 27. Each newly selected path
is a path in the residual graph. The public network remembers all real edges
of the public search certificates after expansion of previous shortcuts. -/

namespace ShortcutComm
open Labels Cover

variable {V : Type} {x y z : V} {G T : Graph V} {xs p : List V} {M : Finset V}

theorem Labels.Route.edges (h : Route G x xs) : pathEdges (x :: xs) ≤ G := by
  induction h with
  | stop x =>
    rintro a b ⟨u,v,h⟩
    have := congrArg List.length h
    simp at this; omega
  | @step x y ys e _ ih =>
    rintro a b ⟨u,v,h⟩
    cases u with
    | nil =>
      simp at h
      obtain ⟨rfl,rfl,_⟩ := h
      exact e
    | cons r u =>
      exact ih _ _ ⟨u,v,(List.cons.inj h).2⟩

theorem Labels.Route.avoids_tail (h : Route (delete M G) x xs) :
    ∀ y ∈ xs, y ∉ M := by
  induction h with
  | stop => simp
  | step e _ ih =>
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hm
    · exact e.2.1
    · exact ih y hm

theorem Labels.Route.avoids (h : Route (delete M G) x xs) (hl : 2 ≤ (x :: xs).length) :
    ∀ y ∈ x :: xs, y ∉ M := by
  intro y hy
  rcases List.mem_cons.mp hy with hy | hy
  · subst y
    cases h with
    | stop => simp at hl
    | step e => exact e.1
  · exact h.avoids_tail y hy

def Through (T : Graph V) (M : Finset V) : Graph V :=
  fun a b => ∃ z ∈ M, Reach T a z ∧ Reach T z b

theorem Through.mono {N : Finset V} (hm : M ⊆ N) (ht : T ≤ Reach G) :
    Through T M ≤ Through G N := by
  rintro a b ⟨z,hz,ha,hb⟩
  exact ⟨z,hm hz,ha.lift ht,hb.lift ht⟩

theorem Through.reach (h : Through T M x y) : Reach T x y := by
  obtain ⟨z,_,a,b⟩ := h
  exact a.trans b

theorem Reach.delete_or_through (M : Finset V) (h : Reach G x y) :
    Reach (delete M G) x y ∨ Through G M x y := by
  obtain ⟨k,w⟩ := h
  induction w with
  | nil => exact .inl (.refl _)
  | @cons x y z _ e w ih =>
    by_cases hx : x ∈ M
    · exact .inr ⟨x,hx,.refl _,(Reach.edge e).trans w.reach⟩
    by_cases hy : y ∈ M
    · exact .inr ⟨y,hy,.edge e,w.reach⟩
    rcases ih with h | ⟨a,ha,hu,hv⟩
    · exact .inl ((Reach.edge ⟨hx,hy,e⟩).trans h)
    · exact .inr ⟨a,ha,(Reach.edge e).trans hu,hv⟩

namespace Bypass
variable [DecidableEq V] {K : ℕ}

structure State (V : Type) where
  paths : List (List V)
  extra : Graph V
  net : Graph V

variable {s : State V}

def removed (s : State V) := pathSet s.paths

def residual (s : State V) (G : Graph V) := delete (removed s) (G ⊔ s.extra)

theorem residual_sup (s : State V) (A B : Graph V) :
    residual s A ⊔ residual s B = residual s (A ⊔ B) := by
  unfold residual
  rw [delete_sup,sup_sup_sup_comm,sup_idem]

structure Invariant (G : Graph V) (K : ℕ) (s : State V) : Prop where
  paths : ∀ p ∈ s.paths, p.Pairwise (Reach G) ∧ p.Nodup ∧ p.length = K
  separate : s.paths.Pairwise fun p q => Disjoint p.toFinset q.toFinset
  real : s.net ≤ G
  witness : s.extra ≤ Through s.net (removed s)
  valid : s.extra ≤ Ahead G
  keeps : ∀ x y, x ∉ removed s → y ∉ removed s → Reach G x y → Reach (residual s G) x y

theorem Invariant.sub (h : Invariant G K s) (hg : DAG G) : residual s G ≤ Ahead G := by
  intro x y e
  rcases e.2.2 with e | e
  · exact ⟨fun he => hg e (he ▸ Reach.refl _),Reach.edge e⟩
  · exact h.valid x y e

theorem Invariant.dag (h : Invariant G K s) (hg : DAG G) : DAG (residual s G) :=
  hg.closure.mono (h.sub hg)

theorem Invariant.reach (h : Invariant G K s) : Reach (residual s G) ≤ Reach G := by
  intro x y a
  apply a.lift
  intro u v e
  exact Or.elim e.2.2 Reach.edge fun b => (h.valid _ _ b).2

def next (s : State V) (p : List V) (T : Graph V) : State V :=
  ⟨p :: s.paths, s.extra ⊔ delete (p.toFinset ∪ removed s) (Through T p.toFinset),
    s.net ⊔ fun x y => T x y ∧ ¬s.extra x y⟩

theorem removed_next (s : State V) (p : List V) (T : Graph V) :
    removed (next s p T) = p.toFinset ∪ removed s := pathSet_cons _ _

theorem Invariant.expand (h : Invariant G K s) :
    T ≤ Reach (next s p T).net := by
  intro a b e
  by_cases he : s.extra a b
  · exact (Through.reach (h.witness a b he)).mono le_sup_left
  · exact .edge (.inr ⟨e,he⟩)


theorem preserve (h : Invariant G K s) (ht : PathBFS.Correct (residual s G) p T)
    (hx : x ∉ removed (next s p T)) (hy : y ∉ removed (next s p T)) (a : Reach G x y) :
    Reach (residual (next s p T) G) x y := by
  rw [removed_next] at hx hy
  have hn := h.keeps x y (fun e => hx (Finset.mem_union_right _ e))
    (fun e => hy (Finset.mem_union_right _ e)) a
  rcases hn.delete_or_through p.toFinset with b | ⟨u,hu,ha,hb⟩
  · apply b.mono
    intro v w e
    unfold residual
    rw [removed_next]
    refine ⟨fun h' => (Finset.mem_union.mp h').elim e.1 e.2.2.1,
      fun h' => (Finset.mem_union.mp h').elim e.2.1 e.2.2.2.1,?_⟩
    exact Or.imp id Or.inl e.2.2.2.2
  · apply Reach.edge
    unfold residual
    rw [removed_next]
    have hu' := List.mem_toFinset.mp hu
    exact ⟨hx,hy,.inr (.inr ⟨hx,hy,u,hu,ht.incoming u hu' x ha,ht.outgoing u hu' y hb⟩)⟩

theorem Invariant.extend (h : Invariant G K s) (hg : DAG G) (hk : 2 ≤ K)
    (w : Route (residual s G) x xs) (hl : (x :: xs).length = K)
    (ht : PathBFS.Correct (residual s G) (x :: xs) T) :
    Invariant G K (next s (x :: xs) T) := by
  have hs : T ≤ residual s G := le_trans ht.sub (sup_le le_rfl w.edges)
  have hr : (next s (x :: xs) T).net ≤ G := by
    apply sup_le h.real
    exact fun _ _ e => Or.resolve_right (hs _ _ e.1).2.2 e.2
  refine ⟨?_,?_,hr,?_,?_,fun _ _ => preserve h ht⟩
  · intro p hp
    rcases List.mem_cons.mp hp with he | hm
    · subst p
      exact ⟨w.ordered.imp (fun r => h.reach _ _ r),w.simple (h.dag hg),hl⟩
    · exact h.paths p hm
  · refine List.pairwise_cons.mpr ⟨?_,h.separate⟩
    intro p hp
    rw [Finset.disjoint_left]
    intro v hv ha
    exact w.avoids (by omega) v (List.mem_toFinset.mp hv)
      (mem_pathSet.mpr ⟨p,hp,List.mem_toFinset.mp ha⟩)
  · rw [removed_next]
    refine sup_le (le_trans h.witness (Through.mono Finset.subset_union_right
      (fun _ _ e => Reach.edge (.inl e)))) ?_
    exact fun _ _ e => Through.mono Finset.subset_union_left h.expand _ _ e.2.2
  · refine sup_le h.valid ?_
    rintro a b ⟨ha,_,z,hz,hu,hv⟩
    have hu' := h.reach _ _ (hu.mono hs)
    have hv' := h.reach _ _ (hv.mono hs)
    refine ⟨fun e => ?_,hu'.trans hv'⟩
    subst b
    have he := hg.antisymm hu' hv'
    exact ha (Finset.mem_union_left _ (he.symm ▸ hz))

def start (V : Type) : State V := ⟨[],⊥,⊥⟩

theorem start_spec (G : Graph V) (K : ℕ) : Invariant G K (start V) := by
  refine ⟨by simp [start],by simp [start],bot_le,bot_le,bot_le,?_⟩
  intro a b _ _ w
  exact w.mono (fun _ _ e => ⟨by simp [removed,start],by simp [removed,start],.inl e⟩)

theorem Invariant.size (h : Invariant G K s) :
    (removed s).card = s.paths.length * K := by
  have ht : ∀ (Q : List (List V)), (∀ p ∈ Q, p.length = K) → Q.flatten.length = Q.length * K := by
    intro Q
    induction Q with
    | nil => simp
    | cons u us ih =>
      intro hu
      rw [List.flatten_cons,List.length_append,hu _ List.mem_cons_self,
        ih (fun q hq => hu q (List.mem_cons_of_mem _ hq)), List.length_cons,Nat.succ_mul]
      exact Nat.add_comm _ _
  unfold removed
  rw [← Initial.total_length (fun p hp => (h.paths p hp).2.1) h.separate]
  exact ht _ fun p hp => (h.paths p hp).2.2

end Bypass
end ShortcutComm
