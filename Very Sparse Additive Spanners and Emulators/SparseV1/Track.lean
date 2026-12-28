import SparseV1.Mult

namespace SparseV1
open SimpleGraph Finset SlackSparsification
attribute [local instance] Classical.propDecidable
variable {V : Type*} {G H : SimpleGraph V} {f : ℕ → V} {a b : ℕ}

structure Track (G H : SimpleGraph V) (f : ℕ → V) (a b : ℕ) : Prop where
  metric : ∀ i j, a ≤ i → i ≤ j → j ≤ b → G.edist (f i) (f j) = ↑(j-i)
  tight : ∀ i j, a ≤ i → i < j → j ≤ b →
    H.edist (f i) (f j) ≤ G.edist (f i) (f j) → H.Adj (f i) (f (i+1))

theorem Track.sub (t : Track G H f a b) {l r} (hl : a ≤ l) (hr : r ≤ b) :
    Track G H f l r :=
  ⟨fun i j hi hij hj => t.metric i j (hl.trans hi) hij (hj.trans hr),
   fun i j hi hij hj => t.tight i j (hl.trans hi) hij (hj.trans hr)⟩

theorem Track.step (t : Track G H f a b) {i} (hi : a ≤ i) (hi' : i < b) :
    G.Adj (f i) (f (i+1)) := edist_eq_one_iff_adj.mp (by
  rw [t.metric i (i+1) hi (by omega) hi']; simp)

theorem Track.inj (t : Track G H f a b) :
    Set.InjOn f ↑(Icc a b) := by
  intro i hi j hj eq
  obtain ⟨hai,hib⟩ := mem_Icc.mp hi
  obtain ⟨haj,hjb⟩ := mem_Icc.mp hj
  rcases le_total i j with h|h
  · have he := t.metric i j hai h hjb
    rw [eq,edist_self] at he
    exact le_antisymm h (Nat.sub_eq_zero_iff_le.mp (by exact_mod_cast he.symm))
  · have he := t.metric j i haj h hib
    rw [eq,edist_self] at he
    exact le_antisymm (Nat.sub_eq_zero_iff_le.mp (by exact_mod_cast he.symm)) h

theorem track_exists (hHG : H ≤ G) {x y : V}
    (hxy : G.Reachable x y) :
    ∃ f : ℕ → V, f 0 = x ∧ f (G.dist x y) = y ∧ Track G H f 0 (G.dist x y) := by
  let miss := fun e : Sym2 V => decide (e ∉ H.edgeSet)
  have ex : ∃ n : ℕ, ∃ p : G.Walk x y, p.length = G.dist x y ∧ p.edges.countP miss = n := by
    obtain ⟨p,hp⟩ := hxy.exists_walk_length_eq_dist
    exact ⟨_,p,hp,rfl⟩
  obtain ⟨p,hp,hmin⟩ := Nat.find_spec ex
  rw [← hp]
  have met (i j : ℕ) (_ : 0 ≤ i) (hij : i ≤ j) (hj : j ≤ p.length) :
      G.edist (p.getVert i) (p.getVert j) = ↑(j-i) := by
    have hr : G.Reachable (p.getVert i) (p.getVert j) :=
      (p.take i).reachable.symm.trans (p.take j).reachable
    rw [← hr.coe_dist_eq_edist, shortest_index_distance G p hp i j hij hj]
  refine ⟨p.getVert,by simp,by simp,met,?_⟩
  intro i j _ hij hj hle
  rw [met i j (by omega) hij.le hj] at hle
  have hr := reachable_of_edist_ne_top (hle.trans_lt (ENat.natCast_lt_top _)).ne
  obtain ⟨q,hq⟩ := hr.exists_walk_length_eq_dist
  have hlen : q.length ≤ j-i := ENat.natCast_le_natCast.mp (by rw [hq,hr.coe_dist_eq_edist]; exact hle)
  let q' := q.transfer G (fun e he => edgeSet_mono hHG (q.edges_subset_edgeSet he))
  let w := (p.take i).append (q'.append (p.drop j))
  have hw : w.length = G.dist x y := by
    have hw' : G.dist x y ≤ w.length := ENat.natCast_le_natCast.mp
      (by rw [hxy.coe_dist_eq_edist]; exact w.edist_le)
    apply le_antisymm _ hw'
    simp only [w,q',Walk.length_append,Walk.take_length,Walk.length_transfer,Walk.drop_length]
    omega
  have hcost : p.edges.countP miss ≤ w.edges.countP miss :=
    hmin.trans_le (Nat.find_min' ex ⟨w,hw,rfl⟩)
  have hq0 : q.edges.countP miss = 0 := List.countP_eq_zero.mpr (by
    intro e he; simp [miss,q.edges_subset_edgeSet he])
  simp only [w,q',Walk.edges_append,Walk.edges_take,Walk.edges_drop,Walk.edges_transfer,
    List.countP_append,hq0] at hcost
  by_contra bad
  have hpos : 0 < ((p.edges.drop i).take (j-i)).countP miss := by
    apply List.countP_pos_iff.mpr
    refine ⟨s(p.getVert i,p.getVert (i+1)), ?_, by simpa [miss] using bad⟩
    apply List.mem_take_iff_getElem.mpr
    refine ⟨0, by simp; omega, ?_⟩
    rw [List.getElem_drop, Walk.getElem_edges]; rfl
  have he := congrArg (List.countP miss) (List.take_append_drop j p.edges)
  rw [show p.edges.take j = p.edges.take i ++ (p.edges.drop i).take (j-i) by
    rw [← List.take_add,Nat.add_sub_of_le hij.le], List.countP_append,List.countP_append] at he
  omega

end SparseV1
