import RestorableShortestPaths.CoreOverlay

/-! # Preferred last-edge unions for dual-failure sourcewise preservation

Preferred routes can depend on the target. Their prefixes need not be
the preferred routes to intermediate vertices. Distance induction proves
that storing one selected last edge per surviving query suffices.
-/

namespace RestorableShortestPaths.Preferred

variable {V : Type*} {G H : Graph V} {s t : V} {p F : Route V}

theorem last_arc {G : Graph V} (h : Shortest G s t p) (hn : p ≠ []) :
    ∃ x a, p = a ++ [(x,t)] ∧ Shortest G s x a ∧ G.adj x t := by
  obtain ⟨x,y,he⟩ : ∃ x y, p = p.dropLast ++ [(x,y)] := ⟨_,_,(List.dropLast_append_getLast hn).symm⟩
  generalize ha : p.dropLast = a at he
  rw [he] at h
  obtain ⟨z,hw,hh⟩ := h.walk.split
  obtain ⟨rfl,adj,tail⟩ := hh.uncons
  obtain rfl := tail.nil_eq
  exact ⟨z,a,he,h.left hw hh,adj⟩

theorem assemble (sub : Subgraph H G) (π : Scheme V) (s : V)
    (hit : ∀ t, Reach G s t → Shortest G s t (π s t))
    (ends : ∀ t x, Reach G s t → Ends (π s t) x t → H.adj x t)
    (t : V) (hr : Reach G s t) : ∃ p, Shortest G s t p ∧ Walk H s t p := by
  generalize hlen : (π s t).length = k
  induction k generalizing t with
  | zero =>
    have hh := (hit t hr).walk
    rw [List.length_eq_zero_iff.mp hlen] at hh
    obtain rfl := hh.nil_eq
    exact ⟨[],.nil s,.nil s⟩
  | succ k ih =>
    have hh := hit t hr
    obtain ⟨x,a,he,ha,hxt⟩ := last_arc hh (by intro h; simp [h] at hlen)
    have hp := hit x ha.walk.reach
    have equal : (π s x).length = a.length := Nat.le_antisymm (hp.min _ ha.walk) (ha.min _ hp.walk)
    have hl : a.length = k := by simpa [he] using hlen
    obtain ⟨q,hq,hH⟩ := ih x ha.walk.reach (equal.trans hl)
    have eq : q.length = a.length := Nat.le_antisymm (hq.min _ ha.walk) (ha.min _ hq.walk)
    have hx := ends t x hr ⟨a,he⟩
    let w := hH.append (Walk.single hx)
    refine ⟨_,⟨w.mono sub,fun z hz => ?_⟩,w⟩
    simpa only [he,List.length_append,eq] using hh.min z hz

theorem sourcewise [DecidableEq V] [Fintype V] {f : Nat} {ρ : Family V}
    (hr : RPTS G f ρ) (S : Finset V) :
    Preserver G (graphOf (overlay G ρ f S)) S Finset.univ f := by
  have sub : Subgraph (graphOf (overlay G ρ f S)) G := overlay_sub hr S
  refine ⟨sub,?_⟩
  intro F hv hf s hs t _
  apply distance_of_witness (Subgraph.without sub F)
  apply assemble (Subgraph.without sub F) (ρ F) s
    (fun u hu => (hr F hv hf).hit hu) _ t
  intro u x hu hx
  have hw := ((hr F hv hf).hit hu).walk
  have hgu := hw.mem_adj hx.mem
  have ha := (Graph.without_adj F).mp hgu
  refine (Graph.without_adj F).mpr ⟨⟨fun he => G.loopless (he ▸ ha.1),Or.inl ?_⟩,ha.2⟩
  exact mem_overlay.mpr ⟨s,hs,F,hv,hf,hu,hx⟩

end RestorableShortestPaths.Preferred

