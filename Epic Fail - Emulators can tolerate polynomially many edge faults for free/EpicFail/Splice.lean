import EpicFail.Segments
namespace EpicFail.Search.Segments
open EpicFail.Odd
variable {V : Type*} [DecidableEq V] {J F : Edges V} {xs : List V}
  {u v x y : V} {a b l : List V} {t k : ℕ}

/-- After the first search has failed, joining the two segments cannot
repeat a vertex. Its only failed edge is exactly the joining edge. -/
theorem splice (full : ∀ z, z ∈ xs) (pass : search (J \ F) xs u v t = none)
    (p : Path (J \ F) u x a) (q : Path (J \ F) y v b)
    (sub : F ⊆ J) (hit : s(x,y) ∈ F) (len : a.length+1+b.length ≤ t) :
    Path J u v (a ++ y::b) ∧ used u (a ++ y::b) ∩ F = {s(x,y)} ∧
    (2 ≤ (a ++ y::b).length ↔ s(x,y) ≠ s(u,v)) := by
  have inc : edges u (a ++ y::b) = edges u a ++ s(x,y)::edges y b := by
    rw [edges_append,p.finish,edges]
  have path : Path J u v (a ++ y::b) := by
    refine ⟨?_,by rw [finish_append,List.getLastD_cons,q.finish],?_⟩
    · intro e he
      rw [inc,List.mem_append,List.mem_cons] at he
      rcases he with h|rfl|h
      · exact (Finset.mem_sdiff.mp (p.inc _ h)).1
      · exact sub hit
      · exact (Finset.mem_sdiff.mp (q.inc _ h)).1
    · rw [← List.cons_append,List.nodup_append]
      exact ⟨p.simple,q.simple,List.disjoint_iff_ne.mp (disjoint full pass p q (by omega))⟩
  have eq : used u (a ++ y::b) ∩ F = {s(x,y)} := by
    ext e
    rw [Finset.mem_inter,used,List.mem_toFinset,inc,List.mem_append,List.mem_cons,
      Finset.mem_singleton]
    constructor
    · rintro ⟨h,hf⟩
      rcases h with h|rfl|h
      · exact ((Finset.mem_sdiff.mp (p.inc _ h)).2 hf).elim
      · rfl
      · exact ((Finset.mem_sdiff.mp (q.inc _ h)).2 hf).elim
    · rintro rfl
      exact ⟨.inr (.inl rfl),hit⟩
  refine ⟨path,eq,?_,?_⟩
  · intro lo same
    exact path.no_direct lo (by rw [used,List.mem_toFinset,inc,← same]; simp)
  · intro ne
    by_contra! small
    simp only [List.length_append,List.length_cons] at small
    have ha := List.eq_nil_of_length_eq_zero (show a.length = 0 by omega)
    have hb := List.eq_nil_of_length_eq_zero (show b.length = 0 by omega)
    subst a b
    exact ne (by rw [show u = x from p.finish,show y = v from q.finish])

/-- Split a violating path at its one failed edge. Edge simplicity forces
both remainder segments to avoid every failed edge. -/
theorem split (p : Path J u v (a ++ y::b)) (fin : a.getLastD u = x)
    (hit : s(x,y) ∈ F) (few : (used u (a ++ y::b) ∩ F).card ≤ 1) :
    Path (J \ F) u x a ∧ Path (J \ F) y v b := by
  have first := p.inc
  have last := p.finish
  have nd := p.simple
  have trail := edge_nodup nd
  rw [finish_append,List.getLastD_cons] at last
  rw [← List.cons_append,List.nodup_append] at nd
  have eq : edges u (a ++ y::b) = edges u a ++ s(x,y)::edges y b := by
    rw [edges_append,fin,edges]
  rw [eq,List.nodup_append,List.nodup_cons] at trail
  have clean : ∀ e ∈ edges u a ++ edges y b, e ∈ J \ F := by
    intro e he
    have mem : e ∈ edges u (a ++ y::b) := by
      rw [eq,List.mem_append,List.mem_cons]
      exact (List.mem_append.mp he).imp_right Or.inr
    refine Finset.mem_sdiff.mpr ⟨first _ mem,fun hf => ?_⟩
    have same : e = s(x,y) := Finset.card_le_one.mp few e
      (Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr mem,hf⟩) _
      (Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr (by rw [eq]; simp),hit⟩)
    subst e
    exact (List.mem_append.mp he).elim
      (fun h => trail.2.2 _ h _ (List.mem_cons_self ..) rfl) trail.2.1.1
  exact ⟨⟨fun e he => clean e (List.mem_append_left _ he),fin,nd.1⟩,
    ⟨fun e he => clean e (List.mem_append_right _ he),last,nd.2.1⟩⟩

def stitch (k : ℕ) (y : V) (A B : Option (List V)) : Option (List V) :=
  match A, B with
  | some a, some b => if a.length+1+b.length ≤ k then some (a ++ y::b) else none
  | _,_ => none

def orient (G : Edges V) (xs : List V) (u v x y : V) (k : ℕ) :=
  stitch k y (search G xs u x k) (search G xs y v k)

theorem take_segments (full : ∀ z, z ∈ xs)
    (p : Path J u x a) (q : Path J y v b) (len : a.length+1+b.length ≤ k) :
    orient J xs u v x y k ≠ none := by
  obtain ⟨c,hc,le⟩ := shortest full p (show a.length ≤ k by omega)
  obtain ⟨d,hd,le'⟩ := shortest full q (show b.length ≤ k by omega)
  simp [orient,hc,hd,stitch,show c.length+1+d.length ≤ k by omega]

theorem oriented_hit (full : ∀ z, z ∈ xs) (pass : search (J \ F) xs u v t = none)
    (sub : F ⊆ J) (hit : s(x,y) ∈ F) (le : k ≤ t)
    (ok : orient (J \ F) xs u v x y k = some l) :
    Path J u v l ∧ used u l ∩ F = {s(x,y)} ∧
    (2 ≤ l.length ↔ s(x,y) ≠ s(u,v)) ∧ l.length ≤ k := by
  unfold orient at ok
  cases left : search (J \ F) xs u x k <;> cases right : search (J \ F) xs y v k <;>
    simp only [left,right,stitch,reduceCtorEq] at ok
  split at ok
  · obtain rfl := Option.some.inj ok
    obtain ⟨r,one,iff⟩ := splice full pass (sound full left).1 (sound full right).1 sub hit (by omega)
    exact ⟨r,one,iff,by simp; omega⟩
  · contradiction

end EpicFail.Search.Segments
