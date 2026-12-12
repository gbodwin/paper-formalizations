import OnlineReachabilityPreservers.SpanOutside

/-! Rotate the exterior around a reverse route reserved at the river terminal. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Span.Trace
open Detour Finset
local notation "Before" => SourceAudit.BeforeIn
variable {n p W k g : ℕ} {rows : Fin p → List (Fin n)} {T : Fin p → Finset (Fin n)}
variable (w : Trace rows W k g T)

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
theorem impossible (h : Clean rows k g) (supply : Supply rows W g T) : False := by
  obtain ⟨a,b,ab,bl,eq,out,skip⟩ := w.widest h
  have l := w.narrow h ab bl eq
  obtain ⟨i,x,hit,cross⟩ := w.inside h (show w.Pair (b-(a+1)) from ⟨a,b,ab,bl,eq,rfl⟩)
  have take : ∃ y u, Route rows (w.v w.l) y u ∧ u.Nodup ∧ w.R ∉ u ∧ u.length ≤ b-(a+1) ∧
      y ∈ rows w.R ∧ block rows W w.R y < block rows W w.R (w.v w.l) ∧ ∀ j ∈ u, T j = ∅ := by
    by_cases small : k ≤ 2*g+12
    · exact supply i x hit _ (by omega) cross _ _ w.endT
    have := h.high
    exact (w.extra (by omega)).supply i x hit _ (by omega) cross _ _ w.endT
  obtain ⟨y,u,path,nd,off,len,on,lt,inactive⟩ := take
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
  have direct := w.reverse_step h ab bl eq
  have combined := ((w.segment bl le_rfl).append back).append (w.segment (Nat.zero_le a) (by omega))
  refine combined.forbidden (join out rev avoid) ?_ direct ?_ h.free
  · simp only [List.mem_append,not_or] at skip ⊢
    exact ⟨⟨skip.1,by simpa using absent a (by omega)⟩,skip.2⟩
  simp only [List.length_append,List.length_ofFn,List.length_singleton]
  have := w.small
  omega

end OnlineReachabilityPreservers.Span.Trace
