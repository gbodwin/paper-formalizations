import VFTSpanners.Moore
/-!
§2.1, Lemma 10(3). Direct each cycle so that its first edge is the fixed
edge u → v. Count paths of length 2c starting with that edge, then choose
the vertex opposite the path. This avoids any rotation multiplicity.
-/
namespace BodwinFlics
open SimpleGraph VFTSpanners Finset
variable {V : Type*} {G : SimpleGraph V} {u v : V} {r : ℕ}

theorem determined_by_midpoint (hg : HighGirth G (2*r))
    {p q : G.Walk u v} (hp : p.IsPath) (hq : q.IsPath)
    (lp : p.length = 2*r) (lq : q.length = 2*r)
    (hm : p.getVert r = q.getVert r) : p = q := by
  have hleft : (p.take r).copy rfl hm = q.take r := by
    refine hg.short_paths_unique ?_ (hq.take r) ?_
    · simpa only [Walk.isPath_copy] using hp.take r
    · simp only [Walk.length_copy, Walk.take_length, lp, lq]
      omega
  have hright : (p.drop r).copy hm rfl = q.drop r := by
    refine hg.short_paths_unique ?_ (hq.drop r) ?_
    · simpa only [Walk.isPath_copy] using hp.drop r
    · simp only [Walk.length_copy, Walk.drop_length, lp, lq]
      omega
  calc
    p = ((p.take r).copy rfl hm).append ((p.drop r).copy hm rfl) := by
      rw [Walk.append_copy_copy, Walk.copy_rfl_rfl, Walk.append_take_drop_eq]
    _ = q := by rw [hleft, hright, Walk.append_take_drop_eq]

variable [Fintype V] [DecidableEq V]
attribute [local instance] Classical.propDecidable

noncomputable def pathsOfLength (G : SimpleGraph V) (u v : V) (t : ℕ) :=
  (G.finsetWalkLength t u v).filter Walk.IsPath

theorem mem_pathsOfLength {p : G.Walk u v} {t : ℕ} :
    p ∈ pathsOfLength G u v t ↔ p.length = t ∧ p.IsPath := by
  rw [pathsOfLength, mem_filter, mem_finsetWalkLength_iff]

theorem midpoint_bound (hg : HighGirth G (2*r)) (u v : V) :
    (pathsOfLength G u v (2*r)).card ≤ Fintype.card V := by
  rw [← card_univ]
  apply card_le_card_of_injOn (fun p : G.Walk u v => p.getVert r)
  · exact fun _ _ => mem_univ _
  · intro p hp q hq hm
    obtain ⟨lp,hp⟩ := mem_pathsOfLength.mp hp
    obtain ⟨lq,hq⟩ := mem_pathsOfLength.mp hq
    exact determined_by_midpoint hg hp hq lp lq hm

theorem extended_path_bound (hg : HighGirth G (2*r)) (d : ℕ)
    (hd : ∀ x, G.degree x ≤ d) (u v : V) (t : ℕ) :
    (pathsOfLength G u v (2*r+t)).card ≤ d^t * Fintype.card V := by
  induction t generalizing u with
  | zero => simpa using midpoint_bound hg u v
  | succ t ih =>
    let extend (x : G.neighborSet u) : Finset (G.Walk u v) :=
      (pathsOfLength G x v (2*r+t)).map ⟨fun p => Walk.cons ((G.mem_neighborSet _ _).mp x.property) p,
        fun _ _ => by simp⟩
    have hsub : pathsOfLength G u v (2*r+(t+1)) ⊆ univ.biUnion extend := by
      intro p hp
      obtain ⟨lp,hp⟩ := mem_pathsOfLength.mp hp
      cases p with
      | nil => simp at lp
      | @cons _ x _ hx p =>
        refine mem_biUnion.mpr ⟨⟨x,hx⟩,mem_univ _,mem_map.mpr ⟨p,?_,rfl⟩⟩
        exact mem_pathsOfLength.mpr ⟨by rw [Walk.length_cons] at lp; omega,hp.of_cons⟩
    calc
      _ ≤ (univ.biUnion extend).card := card_le_card hsub
      _ ≤ ∑ x, (extend x).card := card_biUnion_le
      _ ≤ ∑ _x : G.neighborSet u, d^t * Fintype.card V := by
        apply sum_le_sum
        intro x _
        simpa only [extend, card_map] using ih x
      _ = G.degree u * (d^t * Fintype.card V) := by
        simp [G.card_neighborSet_eq_degree]
      _ ≤ d * (d^t * Fintype.card V) := Nat.mul_le_mul_right _ (hd _)
      _ = _ := by rw [pow_succ']; ring

/-- An undirected cycle through the given edge has a unique traversal
beginning with that edge in the specified direction. Represent it by its
remaining walk and require the full walk to be a simple cycle. -/
noncomputable def cyclesThrough (e : G.Adj u v) (L : ℕ) : Finset (G.Walk v u) :=
  (G.finsetWalkLength (L-1) v u).filter (fun p => (Walk.cons e p).IsCycle)

theorem lemma10_edge_count (hg : HighGirth G (2*r)) (d : ℕ)
    (hd : ∀ x, G.degree x ≤ d) (e : G.Adj u v) (c : ℕ) (hc : 1 ≤ c) :
    (cyclesThrough e (2*r+2*c)).card ≤ d^(2*c-1) * Fintype.card V := by
  apply le_trans _ (extended_path_bound hg d hd v u (2*c-1))
  apply card_le_card
  intro p hp
  obtain ⟨hl,hc'⟩ := mem_filter.mp hp
  exact mem_pathsOfLength.mpr ⟨(mem_finsetWalkLength_iff.mp hl).trans (by omega),
    ((Walk.cons_isCycle_iff p e).mp hc').1⟩

end BodwinFlics
