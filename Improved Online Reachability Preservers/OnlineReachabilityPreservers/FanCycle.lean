import OnlineReachabilityPreservers.FanLayer

/-! A cycle-specific obstruction. Only bridges matching both river endpoints
and finishing on the complementary route are tested. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Detour
open Finset
local notation "Before" => SourceAudit.BeforeIn
variable {I V : Type*} [LinearOrder I] [DecidableEq V] {rows kept : I → List V} {h k t : ℕ}

/-- For each short cycle, rotate to its last row. Fewer than t rows outside
the cycle must hit the indicated longer bridges. The set may depend on
the entire cycle, including its labels and both endpoints. -/
def CycleCover (rows : I → List V) (k h t : ℕ) : Prop :=
  ∀ ⦃i x y a⦄, Before rows i x y → Route rows y x a → a.Nodup → a.length ≤ h →
    (∀ j ∈ a, j < i) →
    ∃ F : Finset I, F.card < t ∧ i ∉ F ∧ (∀ j ∈ a, j ∉ F) ∧
      ∀ ⦃d⦄, k < d+2 → d+2 ≤ a.length*(h+1)+1 →
        ∀ b : Bridge (Before rows) d, b.river = i → b.vertex 0 = x →
          b.vertex (Fin.last (d+1)) = y → b.arc (Fin.last d) ∈ a → ∃ j, b.arc j ∈ F

theorem fan_no_cycle (ss : ∀ i, (rows i).Nodup) (sub : ∀ i, (kept i).Sublist (rows i))
    (rev : ∀ P v, v ∈ kept P → ∀ (allowed : I → Prop) (F : Finset I), F.card < t →
      GuardReverses rows kept h h (fun j z => j ∉ F ∧ (z = v → allowed j)))
    (free : HalfBridgeFree (Before rows) k) (cover : CycleCover rows k h t) :
    NoCycle kept h := by
  intro i x y a xy route simple avoid size
  have cycle : Route kept x x (i::a) := .cons xy route
  obtain ⟨j,u,v,b,step,back,len,nd,off,earlier⟩ :=
    latest cycle (List.nodup_cons.mpr ⟨avoid,simple⟩) (by simp)
  have one : (b ++ [j]).Nodup := List.nodup_append_comm.mpr (List.nodup_cons.mpr ⟨off,nd⟩)
  rw [List.length_cons] at len
  have short : b.length ≤ h := by omega
  have old := listBefore_of_sublist (ss j) (sub j) step
  obtain ⟨F,small,_,clear,hit⟩ := cover old (back.lift ss sub) nd short earlier
  obtain ⟨c,r,clean,bound,apart⟩ := rev j v step.2.1 (fun l => l ∈ b) F small
    back (.single step) one (by simpa using short) short (fun l m _ => ⟨clear l m,fun _ => m⟩)
  obtain ⟨d,le,bridge,river,start,last,guard⟩ := r.exact_bridge clean (apart j (by simp))
    old (Nat.succ_le_succ bound)
  have final : bridge.arc (Fin.last d) ∈ b := (guard (Fin.last d)).2 last
  by_cases fits : d+2 ≤ k
  · exact free fits bridge (by rw [river]; exact earlier _ final)
  obtain ⟨q,bad⟩ := hit (by omega) le bridge river start last final
  exact (guard q).1 bad

theorem fan_core [Fintype I] [Fintype V] (rows : I → List V)
    (ss : ∀ i, (rows i).Nodup) (pos : 0 < h) (many : 0 < t)
    (free : HalfBridgeFree (Before rows) k) (cover : CycleCover rows k h t) :
    ∃ kept : I → List V, (∀ i, (kept i).Sublist (rows i)) ∧
      (∑ i, (rows i).length) ≤ ((4*(h*t))^2)^h*∑ i, (kept i).length ∧
      HalfBridgeFree (Before kept) k ∧ NoCycle kept h := by
  obtain ⟨out,sub,mass,rev⟩ := fan_layers rows ss pos many h
  refine ⟨out,sub,mass,?_,fan_no_cycle ss sub rev free cover⟩
  intro d small bridge late
  exact free small (bridge.mapVertices id Function.injective_id
    (fun i _ _ e => listBefore_of_sublist (ss i) (sub i) e)) late

end OnlineReachabilityPreservers.Detour
