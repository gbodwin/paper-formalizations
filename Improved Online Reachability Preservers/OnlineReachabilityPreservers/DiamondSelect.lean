import OnlineReachabilityPreservers.DiamondGuard

/-! From the two turn cuts to many positions surviving a common width. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Detour
open Finset MixedBlock
local notation "Before" => SourceAudit.BeforeIn
variable {n p M W D L : ℕ} {rows : Fin p → List (Fin n)}

theorem diamond_select (ss : ∀ i, (rows i).Nodup) (free : HalfBridgeFree (Before rows) 6)
    (one : ∀ ⦃i j x y⦄, i ≠ j → x ∈ rows i → x ∈ rows j → y ∈ rows i → y ∈ rows j → x = y)
    (mass : M ≤ 2*∑ i, (rows i).length) (pos : 0 < W)
    (tail : 20000*(p*L) ≤ M) (low : 20000*(n*D) ≤ M)
    (far : 20000*(farEnds rows W D L).card ≤ M) :
    ∃ T : Fin p → Finset (Fin n), (∀ i, T i ⊆ (rows i).toFinset) ∧
      M ≤ 12800 * ∑ i, (T i).card ∧ HalfBridgeFree (Before (marked rows W T)) 6 := by
  obtain ⟨kept,sub,gain,turn⟩ := turn_cut rows ss 4
  obtain ⟨E,cost,near⟩ := diamond_loss rows W D L
  obtain ⟨T,on,par,size⟩ := pick_parity rows kept (fun i => (sub i).nodup (ss i)) E W
  refine ⟨T,fun i x h => List.mem_toFinset.mpr ((sub i).subset (on i x h).1),by omega,?_⟩
  have lift {i x y} (hx : x ∈ T i) (hy : y ∈ T i) (xy : Before rows i x y) :
      Before kept i x y :=
    (listBefore_sublist_iff (ss i) (sub i) (on i x hx).1 (on i y hy).1).mpr xy
  apply diamond_guard ss free one pos
  intro i a c x y z ia ic ac xi yi xa za zc yc yx xz zy
  have robust := turn ia ic ac (lift yi xi yx) (lift xa za xz) (lift zc yc zy)
  exact ⟨yx.2.2,near i y x (on i x xi).2 ⟨yx,robust.1⟩,par i y x yi xi⟩

end OnlineReachabilityPreservers.Detour
