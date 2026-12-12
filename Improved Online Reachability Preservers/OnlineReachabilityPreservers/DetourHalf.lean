import OnlineReachabilityPreservers.DetourTerminal

/-! Reverse all but the last-arriving row around a directed cycle. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Detour
open Finset
local notation "Before" => SourceAudit.BeforeIn
variable {I V : Type*} [DecidableEq V] {rows kept : I → List V} {h : ℕ}

private theorem split_at_row {x y : V} {i : I} {a b : List I}
    (r : Route rows x y (a ++ i :: b)) :
    ∃ u v, Before rows i u v ∧ Route rows x u a ∧ Route rows v y b := by
  induction a generalizing x with
  | nil =>
    cases r with
    | cons step tail => exact ⟨_,_,step,.nil _,tail⟩
  | cons j a ih =>
    cases r with
    | cons step tail =>
      obtain ⟨u,v,cmp,l,t⟩ := ih tail
      exact ⟨u,v,cmp,.cons step l,t⟩

variable [LinearOrder I]

/-- Rotate the short cycle to start with its latest row. -/
theorem latest {x : V} {a : List I} (cycle : Route rows x x a) (nd : a.Nodup)
    (ne : a ≠ []) :
    ∃ i u v b, Before rows i u v ∧ Route rows v u b ∧ b.length+1 = a.length ∧
      b.Nodup ∧ i ∉ b ∧ ∀ j ∈ b, j < i := by
  have nonempty : a.toFinset.Nonempty := by
    cases a with
    | nil => contradiction
    | cons i rest => exact ⟨i,by simp⟩
  let i := a.toFinset.max' nonempty
  have mem : i ∈ a := List.mem_toFinset.mp (max'_mem _ _)
  have upper (j) (hj : j ∈ a) : j ≤ i := le_max' _ _ (List.mem_toFinset.mpr hj)
  obtain ⟨front,back,split⟩ := List.mem_iff_append.mp mem
  have e : (back ++ front).Nodup ∧ i ∉ (back ++ front) := by
    have rotated := List.nodup_append_comm.mp (show (front ++ i :: back).Nodup from split ▸ nd)
    exact (List.nodup_cons.mp rotated).symm
  obtain ⟨u,v,step,l,r⟩ := split_at_row (show Route rows x x (front ++ i :: back) by rw [← split]; exact cycle)
  refine ⟨i,u,v,back ++ front,step,r.append l,?_,e.1,e.2,?_⟩
  · rw [split,List.length_append,List.length_append,List.length_cons]
    omega
  intro j hj
  refine lt_of_le_of_ne (upper j ?_) (fun eq => e.2 (eq ▸ hj))
  rw [split]
  rcases List.mem_append.mp hj with m|m
  · exact List.mem_append.mpr (.inr (List.mem_cons_of_mem i m))
  exact List.mem_append.mpr (.inl m)

theorem noCycle_of_terminal (ss : ∀ i, (rows i).Nodup) (sub : ∀ i, (kept i).Sublist (rows i))
    (rev : ∀ P v, v ∈ kept P → ∀ allowed : I → Prop,
      GuardReverses rows kept h h (fun j z => z = v → allowed j))
    (free : HalfBridgeFree (Before rows) (h*(h+1)+1)) : NoCycle kept h := by
  intro i x y a xy route simple avoid size
  have cycle : Route kept x x (i::a) := .cons xy route
  obtain ⟨j,u,v,b,step,back,len,nd,off,earlier⟩ :=
    latest cycle (List.nodup_cons.mpr ⟨avoid,simple⟩) (by simp)
  have one : (b ++ [j]).Nodup := List.nodup_append_comm.mpr (List.nodup_cons.mpr ⟨off,nd⟩)
  rw [List.length_cons] at len
  have short : b.length ≤ h := by omega
  obtain ⟨c,r,clean,bound,apart⟩ := rev j v step.2.1 (fun k => k < j)
    back (.single step) one (by simpa using short) short (fun k m _ _ => earlier k m)
  obtain ⟨d,le,bridge,river,last⟩ := r.bridge clean (apart j (by simp))
    (listBefore_of_sublist (ss j) (sub j) step)
    (Nat.succ_le_succ (bound.trans (Nat.mul_le_mul_right _ short)))
  exact free le bridge (by rw [river]; exact last rfl)

/-- Half exclusion suffices, at the cost of a second sampling factor
in each layer to reserve the vertices at which auxiliary steps end. -/
theorem eliminate_half_cycles [Fintype I] [Fintype V] (rows : I → List V)
    (ss : ∀ i, (rows i).Nodup) (pos : 0 < h)
    (free : HalfBridgeFree (Before rows) (h*(h+1)+1)) :
    ∃ kept : I → List V, (∀ i, (kept i).Sublist (rows i)) ∧
      (∑ i, (rows i).length) ≤ ((4*h)^2)^h*∑ i, (kept i).length ∧ NoCycle kept h := by
  obtain ⟨kept,sub,mass,rev⟩ := terminal_layers rows ss pos h
  exact ⟨kept,sub,mass,noCycle_of_terminal ss sub rev free⟩

end OnlineReachabilityPreservers.Detour
