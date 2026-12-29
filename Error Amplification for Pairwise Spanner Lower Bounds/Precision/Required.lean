import Extension.Detour
import Consequences.Limits
open SimpleGraph Finset Amplification Amplification.Product Extension
open scoped Classical
namespace Consequences
noncomputable section
variable {V : Type} {k : ℕ} {G : SimpleGraph V} {T : Finset V} {u v : Fin k → T}

theorem exactly (hk : 0 < k) (hr : ∀ j, G.Reachable (vec u j) (vec v j))
    (i : Fin k) (e : Sym2 (Node T k)) :
    LayerEdge i e ∧ Requires (graph G T k) (first hk u) (last hk v) e ↔
      ∃ b : Sym2 V, Requires G (vec u i) (vec v i) b ∧ Sym2.map (lift u v i) b = e := by
  constructor
  · rintro ⟨he,need⟩
    have every (p : G.Walk (vec u i) (vec v i))
        (hp : p.length = G.dist (vec u i) (vec v i)) :
        ∃ b ∈ p.edges, Sym2.map (lift u v i) b = e := by
      by_contra no
      let A := (graph G T k).deleteEdges {e}
      have avail (j : Fin k) : ∃ q : A.Walk (lift u v j (vec u j)) (lift u v j (vec v j)),
          q.length = G.dist (vec u j) (vec v j) := by
        by_cases eq : j = i
        · subst j
          let F : G →g graph G T k := ⟨lift u v i,fun h => copy_adj i _ h⟩
          have sub : ∀ b ∈ (p.map F).edges, b ∈ A.edgeSet := by
            intro b hb
            rw [edgeSet_deleteEdges]
            refine ⟨(p.map F).edges_subset_edgeSet hb,?_⟩
            intro h
            rw [Walk.edges_map] at hb
            obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hb
            exact no ⟨c,hc,h⟩
          exact ⟨(p.map F).transfer A sub,by rw [Walk.length_transfer,Walk.length_map,hp]⟩
        obtain ⟨q,hq⟩ := (hr j).exists_walk_length_eq_dist
        let F : G →g A := ⟨lift u v j,fun {x y} h => by
          refine ⟨copy_adj j _ h,?_⟩
          intro bad
          have a : s(lift u v j x,lift u v j y) = e := ((fromEdgeSet_adj ..).mp bad).1
          have lvl : j.val*k = i.val*k := he (lift u v j x) (by rw [← a]; exact Sym2.mem_mk_left ..)
          exact eq (Fin.ext (Nat.eq_of_mul_eq_mul_right hk lvl))⟩
        exact ⟨q.map F,by rw [Walk.length_map,hq]⟩
      obtain ⟨w,hw⟩ := avoiding hk u v he avail
      have sub : A ≤ graph G T k := deleteEdges_le _
      have mem := need.2 (w.mapLe sub) (by rw [Walk.length_mapLe,hw,exact_distance hk u v hr])
      rw [mapLe_edges] at mem
      have h := w.edges_subset_edgeSet mem
      rw [edgeSet_deleteEdges] at h
      exact h.2 rfl
    obtain ⟨p,hp⟩ := (hr i).exists_walk_length_eq_dist
    obtain ⟨b,_,hb⟩ := every p hp
    refine ⟨b,⟨hr i,?_⟩,hb⟩
    intro w hw
    obtain ⟨c,hc,e'⟩ := every w hw
    have inj : Function.Injective (lift u v i) := by
      intro x y h
      simpa only [lift,copy_x] using congrArg (fun a => (lay T k).x a i) h
    rwa [Sym2.map.injective inj (hb.trans e'.symm)]
  · rintro ⟨b,hb,rfl⟩
    exact ⟨layer_map i _,lifted_required hk hr i hb⟩
end
end Consequences
