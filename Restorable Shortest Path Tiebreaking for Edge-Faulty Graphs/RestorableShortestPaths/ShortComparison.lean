import RestorableShortestPaths.ShortAccess

/-! Crossing a short final leg with the first replacement path.
Only hop lengths are compared when a segment is reversed. -/
namespace RestorableShortestPaths.InternalFaults.Short
open Long
variable {V : Type*} {G : Graph V} {S : Finset V} {ρ : Family V}
  {s t x y u v : V} {e f d : Arc V} {a b p q r : Route V} {L : Nat} {w : Arc V → Int}

/-- The comparison suffix need not be shortest in the first surviving
graph. Split at the second edge in the graph where it was selected. -/
theorem cross (hp : Shortest (G.delete e) s t p) (hf : f ∈ p)
    (hq : Shortest (G.delete d) x t q) (live : Avoids q e) (hit : ¬ Avoids q f)
    (hw : Walk (G.without [e,f]) x t r) :
    ∃ z, Walk (G.without [e,f]) s t z ∧ z.length ≤ p.length+q.length+r.length := by
  rw [pair_comm] at hw ⊢
  obtain ⟨a,b,rfl⟩ := List.mem_iff_append.mp hf
  have wa := livePrefix hp
  obtain ⟨u,v⟩ := f
  rcases not_avoids.mp hit with hm|hm
  · obtain ⟨l,g,rfl⟩ := List.mem_iff_append.mp hm
    have wl := (livePrefix hq).of_delete
    have leg : Walk ((G.delete e).delete (u,v)) x u l :=
      (wl.1.of_delete.1.delete (avoids_append.mp live).1).delete wl.2
    exact ⟨_,(wa.append leg.reverse).append hw,
      by simp only [List.length_append,List.length_cons,rev_length];omega⟩
  obtain ⟨l,g,rfl⟩ := List.mem_iff_append.mp hm
  obtain ⟨hg,ag,_⟩ := Cutoff.cut_shortest hq
  have free := (avoids_cons.mp (avoids_append.mp live).2).2
  have leg : Walk ((G.delete e).delete (u,v)) u t g :=
    (hg.walk.of_delete.1.delete free).delete (avoids_swap.mp ag)
  exact ⟨_,wa.append leg,by simp only [List.length_append,List.length_cons];omega⟩

theorem far_avoid {π : Scheme V} (far : inside (high G π S t L) [e]) (hw : Walk G x t q)
    (len : q.length ≤ L) : Avoids q e := by
  have h := far _ List.mem_cons_self
  obtain ⟨u,v⟩ := e
  by_contra hn
  rcases not_avoids.mp hn with hm|hm
  · obtain ⟨l,r,rfl,_,_,wr⟩ := hw.cutArc hm
    have hl := h.2.2 _ wr
    simp only [List.length_append,List.length_cons] at len
    omega
  · obtain ⟨l,r,rfl,_,_,wr⟩ := hw.cutArc hm
    have hl := h.1.2 _ wr
    simp only [List.length_append,List.length_cons] at len
    omega

theorem cross_bound [Fintype V] (hL : 0<L) (gen : Generates G 1 w ρ)
    (res : Residual G ρ S t L s e f)
    (hp : Shortest (G.without [e,f]) s t (a++b))
    (wa : Walk (G.without [e,f]) s x a) (wb : Walk (G.without [e,f]) x t b)
    (ne : x ≠ t) (len : b.length ≤ L)
    (hy : y ∈ S) (hd : d ∈ ρ [] y t) (hx : x ∈ vertices t (ρ [d] y t))
    (ab : Avoids b d) :
    (a++b).length ≤ (ρ [] s t).length+2*(L*L)+2*L ∨
    ∃ r z, Shortest (G.without [e,f]) s t r ∧ Ends r z t ∧ z ∈ preds G ρ 1 S t := by
  have hπ : Tiebreaking G (ρ []) := gen.rpts [] (by simp [Valid]) (by simp)
  have hdv := valid hπ hd
  have sel := gen.rpts [d] hdv (by simp)
  have hj : Reach (G.without [d]) y t := by
    by_contra hn
    simp [sel.miss hn,vertices,ne] at hx
  have opt := sel.hit hj
  obtain ⟨l,q,eq,wl,wq⟩ := opt.walk.cutVertex hx
  rw [eq] at opt
  have hq := opt.right wl wq
  have cmp := hq.min _ ((wb.mono (G.without_sub [e,f])).delete ab)
  have live := far_avoid (far_endpoints hπ res.source res.first
    (fun hm => res.expensive (.inl hm))) wq.of_delete.1 (cmp.trans len)
  by_cases av : Avoids q f
  · have survive : Walk (G.without [e,f]) x t q := (wq.of_delete.1.delete av).delete live
    obtain ⟨z,hz⟩ := Cutoff.final_arc wq (fun h => ne (Walk.nil_eq
      (h ▸ wq : Walk (G.without [d]) x t [])))
    right
    refine ⟨a++q,z,⟨wa.append survive,?_⟩,Cutoff.append_last _ hz,
      mem_preds.mpr ⟨y,hy,[d],hdv,by simp,hj,?_⟩⟩
    · intro r wr
      exact (show (a++q).length ≤ (a++b).length by simp [cmp]).trans (hp.min _ wr)
    · rw [eq];exact Cutoff.append_last _ hz
  have hr := gen.rpts [e] (valid hπ res.first) (by simp)
  have one := hr.hit (active hr res.second)
  obtain ⟨r,wr,lr⟩ := cross one res.second hq live av wb
  have ub := one_cost hL gen res
  have lm := hp.min _ wr
  left
  omega

end RestorableShortestPaths.InternalFaults.Short
