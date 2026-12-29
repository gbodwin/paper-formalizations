import ShortcutComm.BFS

/-! Lemmas 11 and 14. The outgoing pass processes the path from the
last vertex back to the first. The incoming pass reverses all directions. -/

namespace ShortcutComm

variable {V : Type} {x y z r : V} {p : List V} {G A B : Graph V}

/-- Exactly the ordered pairs of consecutive vertices of a sequence. -/
def pathEdges (p : List V) : Graph V := fun x y =>
  ∃ a b : List V, p = a ++ x :: y :: b

theorem pathEdges_cons (r : V) (p : List V) : pathEdges p ≤ pathEdges (r :: p) := by
  rintro x y ⟨a,b,hab⟩
  exact ⟨r :: a,b,by rw [hab]; rfl⟩

theorem pathEdges_rev (p : List V) : rev (pathEdges p.reverse) = pathEdges p := by
  funext x y
  apply propext
  constructor
  · rintro ⟨a,b,h⟩
    refine ⟨b.reverse,a.reverse,?_⟩
    simpa [List.reverse_append, List.append_assoc] using congrArg List.reverse h
  · rintro ⟨a,b,h⟩
    exact ⟨b.reverse,a.reverse,by simp [h, List.reverse_append, List.append_assoc]⟩

theorem pathEdges_reach (r : V) (h : x ∈ p) : Reach (pathEdges (r :: p)) r x := by
  induction p generalizing r with
  | nil => simp at h
  | cons u us ih =>
    have e : pathEdges (r :: u :: us) r u := ⟨[],us,rfl⟩
    rcases List.mem_cons.mp h with h | h
    · subst x
      exact .edge e
    · exact (Reach.edge e).trans ((ih u h).mono (pathEdges_cons r _))

def delete (D : Finset V) (G : Graph V) : Graph V :=
  fun a b => a ∉ D ∧ b ∉ D ∧ G a b

theorem delete_le (D : Finset V) (G : Graph V) : delete D G ≤ G :=
  fun _ _ e => e.2.2

theorem delete_sup (D : Finset V) (A B : Graph V) :
    delete D A ⊔ delete D B = delete D (A ⊔ B) := by
  funext x y
  apply propext
  change (_ ∧ _ ∧ A x y) ∨ (_ ∧ _ ∧ B x y) ↔ _ ∧ _ ∧ (A x y ∨ B x y)
  constructor
  · rintro (⟨a,b,c⟩ | ⟨a,b,c⟩)
    · exact ⟨a,b,Or.inl c⟩
    · exact ⟨a,b,Or.inr c⟩
  · rintro ⟨a,b,c | c⟩
    · exact Or.inl ⟨a,b,c⟩
    · exact Or.inr ⟨a,b,c⟩

theorem Reach.avoid {D : Finset V} (h : Reach G x y)
    (ha : ∀ u ∈ D, ¬ Reach G u y) : Reach (delete D G) x y := by
  obtain ⟨k,w⟩ := h
  suffices Walk (delete D G) x y k from this.reach
  induction w with
  | nil => exact .nil _
  | @cons x v z k e tail ih =>
    have hx : x ∉ D := fun hx => ha x hx (.cons e tail : Walk G x z (k+1)).reach
    have hv : v ∉ D := fun hv => ha v hv tail.reach
    exact .cons ⟨hx,hv,e⟩ (ih ha)

namespace PathBFS

open Protocol BFS
noncomputable section

variable [Fintype V] [DecidableEq V]

def empty (V : Type) : Tree V := ⟨∅, ⊥⟩

def extra (D : Finset V) (r : V) : Protocol (Graph V) (Graph V) (Tree V) :=
  if r ∈ D then done (empty V) else (bfsOut r).localize (delete D) (delete D)

def Closed (G : Graph V) (D : Finset V) : Prop :=
  ∀ u ∈ D, ∀ v, Reach G u v → v ∈ D

structure ExtraSpec (G : Graph V) (D : Finset V) (r : V) (U : Tree V) : Prop where
  sub : U.edges ≤ G
  disj : Disjoint D U.vs
  sound : ∀ x ∈ U.vs, Reach G r x
  covers : ∀ x, Reach G r x → x ∉ D → x ∈ U.vs ∧ Reach U.edges r x

theorem extra_spec (D : Finset V) (r : V) (hc : Closed (A ⊔ B) D) :
    ExtraSpec (A ⊔ B) D r ((extra D r).out A B) ∧
    (extra D r).cost A B ≤ ((extra D r).out A B).vs.card * (2 * roundBits V) := by
  unfold extra
  split
  · rename_i hr
    refine ⟨⟨bot_le, ?_, ?_, ?_⟩, Nat.zero_le _⟩
    · simp [empty]
    · simp [empty]
    · exact fun x w hn => False.elim (hn (hc r hr x w))
  · rename_i hr
    simp only [out_localize, cost_localize]
    obtain ⟨h, hb⟩ := bfsOut_spec (delete D A) (delete D B) r
    rw [delete_sup] at h
    refine ⟨⟨le_trans h.sub (delete_le D _), ?_, ?_, ?_⟩, hb⟩
    · rw [Finset.disjoint_left]
      intro x hxD hx
      obtain ⟨k, w⟩ := (h.vertices x).mp hx
      cases k with
      | zero => exact hr (w.zero_eq.symm ▸ hxD)
      | succ k =>
        obtain ⟨_, _, e⟩ := w.last
        exact e.2.1 hxD
    · exact fun x hx => ((h.vertices x).mp hx).mono (delete_le D _)
    · intro x w hx
      have w' := w.avoid (D := D) fun u hu hux => hx (hc u hu x hux)
      exact ⟨(h.vertices x).mpr w', (h.reach_iff x).mpr w'⟩

def join (T U : Tree V) : Tree V := ⟨T.vs ∪ U.vs, T.edges ⊔ U.edges⟩

def pass : List V → Protocol (Graph V) (Graph V) (Tree V)
  | [] => done (empty V)
  | r :: p => (pass p).bind fun t => (extra t.vs r).map (join t)

structure PassSpec (G : Graph V) (p : List V) (T : Tree V) : Prop where
  sub : T.edges ≤ G
  vertices : ∀ x, x ∈ T.vs ↔ ∃ r ∈ p, Reach G r x
  covers : ∀ r ∈ p, ∀ x, Reach G r x → Reach (T.edges ⊔ pathEdges p) r x

variable {T U : Tree V}

omit [Fintype V] [DecidableEq V] in
theorem PassSpec.closed (h : PassSpec G p T) : Closed G T.vs := by
  intro x hx y w
  obtain ⟨u, hu, hw⟩ := (h.vertices x).mp hx
  exact (h.vertices y).mpr ⟨u,hu,hw.trans w⟩

omit [Fintype V] in
theorem PassSpec.extend (h : PassSpec G p T) (hu : ExtraSpec G T.vs r U) :
    PassSpec G (r :: p) (join T U) := by
  have inc : T.edges ⊔ pathEdges p ≤ (join T U).edges ⊔ pathEdges (r :: p) :=
    sup_le_sup (show T.edges ≤ T.edges ⊔ U.edges from le_sup_left) (pathEdges_cons r p)
  refine ⟨sup_le h.sub hu.sub, ?_, ?_⟩
  · intro x
    change x ∈ T.vs ∪ U.vs ↔ _
    rw [Finset.mem_union]
    constructor
    · rintro (hx | hx)
      · obtain ⟨u, hm, w⟩ := (h.vertices x).mp hx
        exact ⟨u,List.mem_cons_of_mem _ hm,w⟩
      · exact ⟨r,List.mem_cons_self,hu.sound x hx⟩
    · rintro ⟨u,hm,w⟩
      rcases List.mem_cons.mp hm with hr | hm
      · subst u
        by_cases hx : x ∈ T.vs
        · exact Or.inl hx
        · exact Or.inr (hu.covers x w hx).1
      · exact Or.inl ((h.vertices x).mpr ⟨u,hm,w⟩)
  · intro u hm x w
    rcases List.mem_cons.mp hm with hr | hm
    · subst u
      by_cases hx : x ∈ T.vs
      · obtain ⟨v,hv,hvx⟩ := (h.vertices x).mp hx
        exact ((pathEdges_reach r hv).mono le_sup_right).trans
          ((h.covers v hv x hvx).mono inc)
      · exact (hu.covers x w hx).2.mono
          (le_trans (show U.edges ≤ T.edges ⊔ U.edges from le_sup_right) le_sup_left)
    · exact (h.covers u hm x w).mono inc

theorem pass_spec (p : List V) (A B : Graph V) :
    PassSpec (A ⊔ B) p ((pass p).out A B) ∧
    (pass p).cost A B ≤ ((pass p).out A B).vs.card * (2 * roundBits V) := by
  induction p with
  | nil =>
    refine ⟨⟨bot_le, ?_, ?_⟩, Nat.zero_le _⟩
    · simp [pass, empty]
    · simp
  | cons r p ih =>
    obtain ⟨hi,bi⟩ := ih
    obtain ⟨hu,bu⟩ := extra_spec _ r hi.closed
    simp only [pass, out_bind, cost_bind, out_map, cost_map]
    refine ⟨hi.extend hu, ?_⟩
    simp only [join, Finset.card_union_of_disjoint hu.disj, Nat.add_mul]
    exact Nat.add_le_add bi bu


/-- The two public unions are constructed locally after the passes. -/
def pathBFS (p : List V) : Protocol (Graph V) (Graph V) (Graph V) :=
  (pass p).bind fun t =>
    ((pass p.reverse).localize rev rev).map fun u =>
      (t.edges ⊔ rev u.edges) ⊔ pathEdges p

structure Correct (G : Graph V) (p : List V) (T : Graph V) : Prop where
  sub : T ≤ G ⊔ pathEdges p
  outgoing : ∀ u ∈ p, ∀ v, Reach G u v → Reach T u v
  incoming : ∀ v ∈ p, ∀ u, Reach G u v → Reach T u v

omit [Fintype V] [DecidableEq V] in
theorem Correct.sound {H : Graph V} (h : Correct G p H) (hp : pathEdges p ≤ Reach G) :
    H ≤ Reach G := le_trans h.sub (sup_le (fun _ _ e => Reach.edge e) hp)

/-- The two tree vertex sets may overlap, hence the factor of two. -/
theorem total_vertices (p : List V) (A B : Graph V) :
    ((pass p).out A B).vs.card + ((pass p.reverse).out (rev A) (rev B)).vs.card ≤
      2 * Fintype.card V := by
  rw [Nat.two_mul]
  exact Nat.add_le_add (Finset.card_le_univ _) (Finset.card_le_univ _)

/-- Lemma 14 in both directions with exact worst-case accounting.
Four identifier widths per visited vertex and at most two passes. -/
theorem pathBFS_spec (p : List V) (A B : Graph V) :
    Correct (A ⊔ B) p ((pathBFS p).out A B) ∧
    (pathBFS p).cost A B ≤ (2 * Fintype.card V) * (2 * roundBits V) := by
  obtain ⟨ho,bo⟩ := pass_spec p A B
  obtain ⟨hi,bi⟩ := pass_spec p.reverse (rev A) (rev B)
  simp only [pathBFS, out_bind, out_map, out_localize, cost_bind, cost_map, cost_localize]
  refine ⟨⟨sup_le_sup (sup_le ho.sub (rev_mono hi.sub)) le_rfl, ?_, ?_⟩, ?_⟩
  · intro u hu v hv
    exact (ho.covers u hu v hv).mono (sup_le_sup le_sup_left le_rfl)
  · intro v hv u hu
    have w := (hi.covers v (List.mem_reverse.mpr hv) u hu.reverse).reverse
    rw [rev_sup, pathEdges_rev] at w
    exact w.mono (sup_le_sup le_sup_right le_rfl)
  · apply le_trans (Nat.add_le_add bo bi)
    rw [← Nat.add_mul]
    exact Nat.mul_le_mul_right _ (total_vertices p A B)

/-- Lemma 11, made explicit. -/
theorem pathBFS_bits (p : List V) (A B : Graph V) :
    (pathBFS p).cost A B ≤ 16 * Fintype.card V * Nat.clog 2 (Fintype.card V + 1) := by
  refine le_trans (pathBFS_spec p A B).2 ?_
  unfold roundBits
  apply le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 2
    (Nat.mul_le_mul_left 2 (Protocol.edge_width V))))
  generalize Fintype.card V = n
  generalize Nat.clog 2 (n+1) = w
  rw [Nat.mul_comm 2 n, ← Nat.mul_assoc, ← Nat.mul_assoc, ← Nat.mul_assoc,
    Nat.mul_assoc n 2 2, Nat.mul_assoc n (2*2) 2, Nat.mul_assoc n (2*2*2) 2,
    Nat.mul_comm n 16]

end
end PathBFS
end ShortcutComm
