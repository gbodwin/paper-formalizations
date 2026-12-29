import EpicFail.Wenger

noncomputable section
namespace EpicFail.Wenger
open EpicFail.Odd EpicFail.Search
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {p : ℕ}
  {u v w x y z : Vertex K p}

theorem square (uv : s(u,v) ∈ graph K p) (vw : s(v,w) ∈ graph K p)
    (wx : s(w,x) ∈ graph K p) (xu : s(x,u) ∈ graph K p) (nd : [v,w,x,u].Nodup) : False := by
  simp at nd
  rcases ends uv with ⟨a,b,rfl,rfl,ab⟩|⟨a,b,rfl,rfl,ab⟩
  · obtain ⟨c,rfl,cb⟩ := stepR vw
    obtain ⟨d,rfl,cd⟩ := stepL wx
    rw [Sym2.eq_swap] at xu
    exact no_square ab cb cd (rel xu) (by rintro rfl; grind) (by rintro rfl; grind)
  · obtain ⟨d,rfl,ad⟩ := stepL vw
    obtain ⟨c,rfl,cd⟩ := stepR wx
    exact no_square ab (rel xu) cd ad (by rintro rfl; grind) (by rintro rfl; grind)

theorem hexagon (uv : s(u,v) ∈ graph K p) (vw : s(v,w) ∈ graph K p)
    (wx : s(w,x) ∈ graph K p) (xy : s(x,y) ∈ graph K p)
    (yz : s(y,z) ∈ graph K p) (zu : s(z,u) ∈ graph K p)
    (nd : [v,w,x,y,z,u].Nodup) : False := by
  simp at nd
  rcases ends uv with ⟨a,b,rfl,rfl,ab⟩|⟨a,b,rfl,rfl,ab⟩
  · obtain ⟨c,rfl,cb⟩ := stepR vw
    obtain ⟨d,rfl,cd⟩ := stepL wx
    obtain ⟨e,rfl,ed⟩ := stepR xy
    obtain ⟨f,rfl,ef⟩ := stepL yz
    rw [Sym2.eq_swap] at zu
    exact no_hexagon ab cb cd ed ef (rel zu) (by rintro rfl; grind) (by rintro rfl; grind)
      (by rintro rfl; grind)
  · obtain ⟨f,rfl,af⟩ := stepL vw
    obtain ⟨e,rfl,ef⟩ := stepR wx
    obtain ⟨d,rfl,ed⟩ := stepL xy
    obtain ⟨c,rfl,cd⟩ := stepR yz
    exact no_hexagon ab (rel zu) cd ed ef af (by rintro rfl; grind) (by rintro rfl; grind)
      (by rintro rfl; grind)

theorem long (uv : s(u,v) ∈ graph K p) (l : List (Vertex K p))
    (path : Path (graph K p) v u l) (min : 2 ≤ l.length) : 5 < l.length := by
  by_contra! small
  obtain ⟨a,rfl⟩ := peel_last (by omega : 0 < l.length) path.finish
  simp at min small
  have nd := path.simple
  have inc := path.inc
  have h := diff uv
  match a with
  | [] => simp at min
  | [w] =>
    simp [Within,edges] at inc
    have triangle : ∀ a b c : Bool, a ≠ b → b ≠ c → c ≠ a → False := by decide
    exact triangle _ _ _ h (diff inc.1) (diff inc.2)
  | [w,x] =>
    simp [Within,edges] at inc
    exact square uv inc.1 inc.2.1 inc.2.2 nd
  | [w,x,y] =>
    simp [Within,edges] at inc
    have odd : ∀ a b c d e : Bool, a ≠ b → b ≠ c → c ≠ d → d ≠ e → e ≠ a → False := by
      intro a b; cases a <;> cases b <;> decide
    exact odd _ _ _ _ _ h (diff inc.1) (diff inc.2.1) (diff inc.2.2.1) (diff inc.2.2.2)
  | [w,x,y,z] =>
    simp [Within,edges] at inc
    exact hexagon uv inc.1 inc.2.1 inc.2.2.1 inc.2.2.2.1 inc.2.2.2.2 nd
  | _::_::_::_::_::_ => simp at small; omega

theorem girth : Baseline.HighGirth (graph K p) 3 := by
  intro C sub cy
  have min := cy.min_size
  obtain ⟨G,x,q,hq,rfl⟩ := cy
  rw [List.toFinset_card_of_nodup hq.isCircuit.isTrail.edges_nodup] at min ⊢
  cases q with
  | nil => simp at min
  | @cons x y _ h w =>
    have uv := sub (List.mem_toFinset.mpr (List.mem_cons_self ..))
    have hw := (SimpleGraph.Walk.cons_isCycle_iff w h).mp hq
    obtain ⟨l,path,_,he⟩ := fromWalk w hw.1
      (fun e he => sub (List.mem_toFinset.mpr (List.mem_cons_of_mem _ he)))
    rw [SimpleGraph.Walk.edges_cons,List.length_cons,he,edges_length] at min ⊢
    have := long uv l path (by omega)
    omega

end EpicFail.Wenger
