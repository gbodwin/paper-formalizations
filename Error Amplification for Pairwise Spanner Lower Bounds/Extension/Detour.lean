import Extension.Missing
open SimpleGraph Finset Amplification Amplification.Product
open scoped Classical
namespace Extension
noncomputable section
variable {V : Type} {k : ℕ} {G : SimpleGraph V} {T : Finset V} {u v : Fin k → T}
lemma walking {edge0 : Sym2 (Node T k)} {i : Fin k} (h : LayerEdge i edge0) (z : Fin k → T) (d n : ℕ)
    (hd : d < k*k) (hn : d+n < k*k) :
    ∃ w : ((graph G T k).deleteEdges {edge0}).Walk (port ⟨d,hd⟩ z) (port ⟨d+n,hn⟩ z), w.length = n := by
  induction n with
  | zero => exact ⟨.nil,rfl⟩
  | succ n ih =>
    obtain ⟨w,hw⟩ := ih (by omega)
    have e : (graph G T k).Adj (port ⟨d+n,by omega⟩ z) (port ⟨d+(n+1),hn⟩ z) := by
      refine (fromRel_adj ..).mpr ⟨?_,Or.inl (.inl ⟨z,⟨d+n,by omega⟩,_,rfl,rfl,rfl⟩)⟩
      intro eq
      have f : d+n = d+(n+1) := congrArg (lay T k).level eq
      omega
    have edge : ((graph G T k).deleteEdges {edge0}).Adj
        (port ⟨d+n,by omega⟩ z) (port ⟨d+(n+1),hn⟩ z) := by
      refine ⟨e,?_⟩
      intro eq
      replace eq := ((fromEdgeSet_adj ..).mp eq).1
      change s(port ⟨d+n,by omega⟩ z,port ⟨d+(n+1),hn⟩ z) = edge0 at eq
      rw [← eq] at h
      have hl : d+n = i.val*k := h _ (Sym2.mem_mk_left ..)
      have hr : d+(n+1) = i.val*k := h _ (Sym2.mem_mk_right ..)
      omega
    exact ⟨w.append edge.toWalk,by simp [hw]⟩
lemma avoiding (hk : 0 < k) (u v : Fin k → T)
    {e : Sym2 (Node T k)} {i : Fin k} (h : LayerEdge i e)
    (hr : ∀ j : Fin k, ∃ p : ((graph G T k).deleteEdges {e}).Walk
      (lift u v j (vec u j)) (lift u v j (vec v j)), p.length = G.dist (vec u j) (vec v j)) :
    ∃ w : ((graph G T k).deleteEdges {e}).Walk (first hk u) (last hk v),
      w.length = (k-1)*k + (lay T k).cost G (first hk u) (last hk v) := by
  let f (i : Fin k) := G.dist (vec u i) (vec v i)
  have aux (n : ℕ) (hn : n ≤ k) :
      ∃ w : ((graph G T k).deleteEdges {e}).Walk (first hk u)
        (port ⟨(n-1)*k,Nat.mul_lt_mul_of_pos_right (by omega) hk⟩ (mix u v n)),
        w.length = (n-1)*k + ∑ j, if j.val < n then f j else 0 := by
    induction n with
    | zero =>
      have hm : mix u v 0 = u := by funext j; simp [mix]
      rw [hm,show port (k:=k) ⟨(0-1)*k,by simp [hk]⟩ u = first hk u from node_ext (by simp [lay,port,first]) (fun _ => rfl)]
      exact ⟨.nil,by simp⟩
    | succ n ih =>
      let i : Fin k := ⟨n,hn⟩
      have h₁ := Nat.mul_lt_mul_of_pos_right (show n-1 < k by omega) hk
      have h₂ := Nat.mul_lt_mul_of_pos_right (show n < k from hn) hk
      have le := Nat.mul_le_mul_right k (Nat.sub_le n 1)
      obtain ⟨p,hp⟩ := ih (by omega)
      have bridge : ∃ w : ((graph G T k).deleteEdges {e}).Walk (port ⟨(n-1)*k,h₁⟩ (mix u v n))
          (port ⟨n*k,h₂⟩ (mix u v n)), w.length = n*k - (n-1)*k := by
        have w := walking (G := G) h (mix u v n) ((n-1)*k) (n*k-(n-1)*k) h₁ (by omega)
        have eq : (⟨(n-1)*k+(n*k-(n-1)*k),by omega⟩ : Fin (k*k)) = ⟨n*k,h₂⟩ := Fin.ext (by dsimp; omega)
        rw [eq] at w
        exact w
      obtain ⟨q,hq⟩ := bridge
      have avail := hr i
      rw [(ends u v i).1,(ends u v i).2] at avail
      obtain ⟨r,hr'⟩ := avail
      have split (j : Fin k) : (if j.val < n+1 then f j else 0) =
          (if j.val < n then f j else 0) + (if j = i then f i else 0) := by
        by_cases h : j = i
        · subst j; simp [i]
        · have he : j.val < n+1 ↔ j.val < n := by have : j.val ≠ n := fun e => h (Fin.ext e); omega
          simp [h,he]
      refine ⟨(p.append q).append r,?_⟩
      simp only [Walk.length_append,hp,hq,hr',split,sum_add_distrib,
        sum_ite_eq',mem_univ,ite_true,Nat.add_sub_cancel]
      change _ + f i = _
      omega
  have hm : mix u v k = v := by funext j; simp [mix]
  have a := aux k le_rfl
  rw [hm] at a
  simp only [Fin.is_lt, ite_true] at a
  exact a

/-- The missing edge may be any required product edge in the layer. -/
theorem full_detour (hk : 0 < k) (hg : TwoColor G)
    (H : SimpleGraph (Node T k)) (le : H ≤ graph G T k)
    (miss : ∀ i : Fin k, ∃ e, LayerEdge i e ∧
      Requires (graph G T k) (first hk u) (last hk v) e ∧ e ∉ H.edgeSet) :
    (graph G T k).edist (first hk u) (last hk v) + ↑(2*k : ℕ) ≤
      H.edist (first hk u) (last hk v) := by
  obtain ⟨_,_,req,_⟩ := miss ⟨0,hk⟩
  obtain ⟨z⟩ := req.1
  obtain ⟨_,hz,_⟩ := Layout.trace (D := lay T k) (R := fun _ => G) (fun _ _ e => step e) z
  have reach (j : Fin k) : G.Reachable (vec u j) (vec v j) := by
    obtain ⟨p,_⟩ := hz j
    exact p.reachable
  by_contra! small
  rw [← req.1.coe_dist_eq_edist,exact_distance hk u v reach,← Nat.cast_add] at small
  have r := edist_ne_top_iff_reachable.mp (ne_top_of_lt small)
  obtain ⟨w,hw⟩ := r.exists_walk_length_eq_edist
  rw [← hw,ENat.natCast_lt_natCast] at small
  have hs : (lay T k).level (first hk u) + w.length <
      (lay T k).level (last hk v) + (lay T k).cost G (first hk u) (last hk v) + 2*k :=
    by rw [show (lay T k).level (first hk u) = 0 from rfl,zero_add]; exact small
  obtain ⟨f,hf,hb,_⟩ := Layout.shortTrace (fun _ _ e => step (le e)) w hs (copies hk u v)
  have sm : ∃ i : Fin k, f i < G.dist (vec u i) (vec v i)+2 := by
    by_contra! bad
    have a := sum_le_sum (s := univ) (fun i _ => bad i)
    rw [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at a
    change _ + ∑ j, G.dist (vec u j) (vec v j) + 2*k > w.length at small
    change (k-1)*k + ∑ j, f j ≤ 0 + w.length at hb
    omega
  obtain ⟨i,hi⟩ := sm
  obtain ⟨e,he,needed,absent⟩ := miss i
  let A := (graph G T k).deleteEdges {e}
  have avail (j : Fin k) : ∃ p : A.Walk (lift u v j (vec u j)) (lift u v j (vec v j)),
      p.length = G.dist (vec u j) (vec v j) := by
    by_cases eq : j = i
    · subst j
      obtain ⟨p,hp⟩ := hf i
      have short := gap hg (p.mapLe inf_le_left) (by rw [Walk.length_mapLe,hp]; exact hi)
      rw [Walk.length_mapLe] at short
      have sub : H ≤ A := by
        intro x y h
        exact ⟨le h,fun eq => absent ((show s(x,y) = e from ((fromEdgeSet_adj ..).mp eq).1) ▸
          (show s(x,y) ∈ H.edgeSet from h))⟩
      let F : (G ⊓ SimpleGraph.comap (lift u v i) H) →g A :=
        ⟨lift u v i,fun e => sub e.2⟩
      exact ⟨p.map F,(Walk.length_map F p).trans short⟩
    · obtain ⟨p,hp⟩ := (reach j).exists_walk_length_eq_dist
      let F : G →g A := ⟨lift u v j,fun {x y} h => by
        refine ⟨copy_adj j _ h,?_⟩
        intro bad
        have a : s(lift u v j x,lift u v j y) = e := ((fromEdgeSet_adj ..).mp bad).1
        have lvl : j.val*k = i.val*k := he (lift u v j x) (by rw [← a]; exact Sym2.mem_mk_left ..)
        exact eq (Fin.ext (Nat.eq_of_mul_eq_mul_right hk lvl))⟩
      exact ⟨p.map F,by rw [Walk.length_map,hp]⟩
  obtain ⟨p,hp⟩ := avoiding hk u v he avail
  have sub : A ≤ graph G T k := deleteEdges_le _
  have mem := needed.2 (p.mapLe sub) (by rw [Walk.length_mapLe,hp,exact_distance hk u v reach])
  rw [mapLe_edges] at mem
  have h := p.edges_subset_edgeSet mem
  rw [edgeSet_deleteEdges] at h
  exact h.2 rfl
end
end Extension
