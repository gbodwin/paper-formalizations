import OnlineReachabilityPreservers.WillowFlat

/-! Keep the original block numbers while restricting every comparison to a set of incidences. -/

set_option autoImplicit false
namespace OnlineReachabilityPreservers.Willow
open Finset Comparison HalfCrossing Crest
open scoped Classical
local notation "Before" => SourceAudit.BeforeIn
variable {n p W : ℕ} {src rows : Family n p} {i : Fin p} {x y z : Fin n}

variable {S T : Finset (Cell n p)} {M r : ℕ}

theorem view_step (nd : ∀ i, (src i).Nodup) (sub : S ⊆ T)
    (e : Before (view src S) i x y) : Before (view src T) i x y :=
  listBefore_of_sublist ((view_sub src T i).nodup (nd i)) (view_mono src sub i) e

theorem Start.mono {b} (e : Start (view src S) i z x b)
    (nd : ∀ i, (src i).Nodup) (sub : S ⊆ T) : Start (view src T) i z x b := by
  cases b
  · obtain ⟨xy,a,c,u,ia,ic,f,g,lt⟩ := e
    exact ⟨view_step nd sub xy,a,c,u,ia,ic,view_step nd sub f,view_step nd sub g,lt⟩
  obtain ⟨xy,a,c,u,ia,ic,⟨f,g,lt⟩|⟨f,g,lt⟩⟩ := e
  · exact ⟨view_step nd sub xy,a,c,u,ia,ic,.inl ⟨view_step nd sub f,view_step nd sub g,lt⟩⟩
  exact ⟨view_step nd sub xy,a,c,u,ia,ic,.inr ⟨view_step nd sub f,view_step nd sub g,lt⟩⟩

theorem Link.mono {b} (e : Link (view src S) i z x b)
    (nd : ∀ i, (src i).Nodup) (sub : S ⊆ T) : Link (view src T) i z x b := by
  refine ⟨(view_mono src sub i).subset e.1,?_⟩
  have via {u v} (h : Via (view src S) i u v) : Via (view src T) i u v := by
    obtain ⟨a,c,t,ia,ic,f,g⟩ := h
    exact ⟨a,c,t,ia,ic,view_step nd sub f,view_step nd sub g⟩
  cases b <;> exact via e.2

theorem Fork.mono (e : Fork src (view src S) W i z)
    (nd : ∀ i, (src i).Nodup) (sub : S ⊆ T) : Fork src (view src T) W i z := by
  obtain ⟨⟨a,b⟩,⟨c,d⟩,u,v,l,g,h⟩ := e
  exact ⟨⟨a,b.mono nd sub⟩,⟨c,d.mono nd sub⟩,u,v,l.mono nd sub,g.mono nd sub,h⟩

theorem retained (s : Sound src) (sub : S ⊆ pieceIncidences src univ)
    (hp : 0 < p) (long : p ≤ M) (cap : mass src ≤ M) (low : M ≤ r*S.card)
    (clear : ∀ v ∈ S, ¬ Fork src (view src S) (M/p) v.1 v.2) :
    RowBand.Flat n p 6 M (charge r) := by
  have total : mass (view src S) = S.card := by
    rw [by_fibers S]
    apply sum_congr rfl
    intro j _
    have same : (view src S j).toFinset = fiber S j := by
      ext x
      simp only [view,List.mem_toFinset,List.mem_filter,decide_eq_true_eq]
      exact ⟨And.right,fun h => ⟨(mem_pieceIncidences.mp (sub (fiber_mem.mp h))).2,h⟩⟩
    rw [← List.toFinset_card_of_nodup ((view_sub src S j).nodup (s.1 j)),same]
  refine flat s.1 (view_sub src S) (s.restrict (view_sub src S)) hp long cap
    (by rwa [total]) ?_
  exact fun i z on => clear (i,z) (fiber_mem.mp (of_decide_eq_true (List.mem_filter.mp on).2))

end OnlineReachabilityPreservers.Willow
