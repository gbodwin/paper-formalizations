import OnlineReachabilityPreservers.SpanOutside

/-! Rotate the exterior around a reverse route reserved at the river terminal. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Span.Trace
open Detour Finset
local notation "Before" => SourceAudit.BeforeIn
variable {n p W k : ℕ} {rows : Fin p → List (Fin n)} {T : Fin p → Finset (Fin n)}
variable (w : Trace rows W k T)

private theorem join {A B C : List (Fin p)} (out : (A ++ C).Nodup) (inside : B.Nodup)
    (avoid : ∀ i ∈ B, i ∉ A ++ C) : (A ++ B ++ C).Nodup := by
  obtain ⟨a,c,ac⟩ := List.nodup_append.mp out
  refine List.nodup_append.mpr ⟨List.nodup_append.mpr ⟨a,inside,?_⟩,c,?_⟩
  · rintro i hi j hj rfl
    exact avoid _ hj (List.mem_append.mpr (.inl hi))
  rintro i hi j hj rfl
  rcases List.mem_append.mp hi with left|right
  · exact ac _ left _ hj rfl
  exact avoid _ right (List.mem_append.mpr (.inr hj))

include w in
theorem impossible (h : Clean rows k) (supply : Supply rows W T) : False := by
  obtain ⟨a,b,ab,bl,eq,out,skip⟩ := w.widest h
  have l := w.small.trans h.high
  obtain ⟨i,x,hit,cross⟩ := w.inside h (show w.Pair (b-(a+1)) from ⟨a,b,ab,bl,eq,rfl⟩)
  obtain ⟨y,u,path,nd,off,len,on,lt,inactive⟩ := supply i x hit _ (by omega) cross _ _ w.endT
  rw [← w.ends] at lt
  have step : Before rows w.R y (w.v 0) :=
    ⟨on,w.river.1,lt_of_not_ge fun le => lt.not_ge (Nat.div_le_div_right le)⟩
  have back := path.append (.single step)
  have rev : (u ++ [w.R]).Nodup := List.nodup_append_comm.mpr (List.nodup_cons.mpr ⟨off,nd⟩)
  have absent (j : ℕ) (jl : j < w.l) : w.r j ∉ u ++ [w.R] := by
    intro mem
    rcases List.mem_append.mp mem with m|m
    · have live := w.hit j jl
      rw [inactive _ m] at live
      exact notMem_empty _ live
    exact w.off h _ jl (List.mem_singleton.mp m)
  have avoid : ∀ j ∈ u ++ [w.R], j ∉ w.labels (b+1) w.l ++ w.labels 0 a := by
    intro j m mem
    rcases List.mem_append.mp mem with right|left
    · obtain ⟨q,_,ql,rfl⟩ := w.mem_labels right
      exact absent q ql m
    obtain ⟨q,_,qa,rfl⟩ := w.mem_labels left
    exact absent q (by omega) m
  have d := (w.descending h ab bl eq).2
  have e := w.same b bl
  have endB := (w.step b bl).2.1
  rw [← eq] at e endB
  rw [e] at d
  have direct : Before rows (w.r a) (w.v (b+1)) (w.v a) :=
    ⟨endB,(w.step a (by omega)).1,lt_of_not_ge fun le => d.not_ge (Nat.div_le_div_right le)⟩
  have combined := ((w.segment bl le_rfl).append back).append (w.segment (Nat.zero_le a) (by omega))
  refine combined.forbidden (join out rev avoid) ?_ direct ?_ h.free
  · simp only [List.mem_append,not_or] at skip ⊢
    exact ⟨⟨skip.1,by simpa using absent a (by omega)⟩,skip.2⟩
  simp only [List.length_append,List.length_ofFn,List.length_singleton]
  have := w.small
  omega

end OnlineReachabilityPreservers.Span.Trace
