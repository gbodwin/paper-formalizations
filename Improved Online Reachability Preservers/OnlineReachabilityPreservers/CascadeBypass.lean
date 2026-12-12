import OnlineReachabilityPreservers.CascadeOutside

/-! A widest repetition can be shortened in one direction. In the
other direction, reversing the river bypasses that repeated path. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Cascade.Quiet
open Detour OnlineReachabilityPreservers.Span Finset
local notation "Before" => SourceAudit.BeforeIn
variable {n p r k W : ℕ} {rows : Fin p → List (Fin n)}
  {T : Fin p → Finset (Fin n)}
variable (h : Quiet rows W k r T) (w : Trace rows W k (r+1) T)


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

include h w in
theorem impossible : False := by
  obtain ⟨a,b,ab,bl,eq,out,skip⟩ := h.widest w
  have l := w.small.trans h.high
  have outer := h.margin w le_rfl w.river (fun j _ jl => h.off w j jl)
    (Nat.zero_le a) ab bl eq
  have endB := (w.step b bl).2.1
  have same := w.same b bl
  rw [← eq] at endB same
  have diff : w.v a ≠ w.v (b+1) := by
    intro e
    apply w.apart a b ab bl eq
    rw [e,← same]
  rcases listBefore_total (paths := rows) (w.step a (by omega)).1 endB diff with rise|direct
  · have path := ((w.segment (Nat.zero_le a) (by omega)).append (.single rise)).append
      (w.segment bl le_rfl)
    have nd : (w.labels 0 a ++ [w.r a] ++ w.labels (b+1) w.l).Nodup := by
      apply join (List.nodup_append_comm.mp out) (by simp)
      rintro j m
      obtain rfl := List.mem_singleton.mp m
      simpa only [List.mem_append,or_comm] using skip
    refine path.forbidden nd ?_ w.river ?_ h.free
    · simp only [List.mem_append,List.mem_singleton,not_or]
      refine ⟨⟨?_,(h.off w a (by omega)).symm⟩,?_⟩
      · intro m
        obtain ⟨i,_,ia,e⟩ := w.mem_labels (show w.R ∈ w.labels 0 a from m)
        exact h.off w i (by omega) e
      intro m
      obtain ⟨i,_,il,e⟩ := w.mem_labels (show w.R ∈ w.labels (b+1) w.l from m)
      exact h.off w i il e
    simp only [List.length_append,List.length_singleton,List.length_ofFn]
    have := w.small
    omega
  obtain ⟨i,x,hit,cross⟩ := h.inside w (show w.Pair (b-(a+1)) from ⟨a,b,ab,bl,eq,rfl⟩)
  obtain ⟨y,u,path,nd,off,len,on,lt,inactive⟩ :=
    w.supply i x hit _ (by omega) cross _ _ w.endT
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
    exact h.off w _ jl (List.mem_singleton.mp m)
  have avoid : ∀ j ∈ u ++ [w.R], j ∉ w.labels (b+1) w.l ++ w.labels 0 a := by
    intro j m mem
    rcases List.mem_append.mp mem with right|left
    · obtain ⟨q,_,ql,rfl⟩ := w.mem_labels right
      exact absent q ql m
    obtain ⟨q,_,qa,rfl⟩ := w.mem_labels left
    exact absent q (by omega) m
  have combined := ((w.segment bl le_rfl).append back).append (w.segment (Nat.zero_le a) (by omega))
  refine combined.forbidden (join out rev avoid) ?_ direct ?_ h.free
  · simp only [List.mem_append,not_or] at skip ⊢
    exact ⟨⟨skip.1,by simpa using absent a (by omega)⟩,skip.2⟩
  simp only [List.length_append,List.length_ofFn,List.length_singleton]
  have := w.small
  omega

end OnlineReachabilityPreservers.Cascade.Quiet
