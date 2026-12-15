import OnlineReachabilityPreservers.ZoneDuneScore
import OnlineReachabilityPreservers.ShortFullClean

/-! Uniform small-budget cleaning for simple indexed full inputs at every cutoff from seven. All four bounds use the original averages. -/

set_option autoImplicit false
namespace OnlineReachabilityPreservers.Detour.Dune
open Finset
open Fork Ledger ShortFull OnlineReachabilityPreservers.Span
local notation "Before" => SourceAudit.BeforeIn
variable {n p h D L : ℕ} {rows core : Fin p → List (Fin n)}
  {i j b : Fin p} {x y z w : Fin n} {l : List (Fin p)}
variable {W M K T s : ℕ}
open scoped Sigma.Lex

theorem indexed (rows : Fin p → List (Fin n)) (ss : ∀ i, (rows i).Nodup)
    (free : BridgeFree (Before rows) (h+5)) (large : 2 ≤ h)
    (room : Region n p) (hn : 0 < n) (hp : 0 < p)
    (dense : n ≤ ∑ i, (rows i).length) :
    let M := ∑ i, (rows i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ BridgeFree (Before clean) (h+5) ∧
      M ≤ 64*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧
      frozenListCaps n p M clean := by
  intro M
  have pn : p ≤ n := (Nat.le_mul_of_pos_left p (by decide : 0 < 40000)).trans room.1
  have long : p ≤ M := pn.trans dense
  by_cases tall : 8*n ≤ M
  · obtain ⟨H,q,fit,out,nd,ok,inside,len,upper,paid⟩ :=
      width rows ss free large room hp tall (show (∑ i, (rows i).length) = M from rfl)
    let D := 4*M/n
    have pos : 0 < D := Nat.div_pos (by omega) hn
    have rowFit : Fintype.card (Fin q) ≤ p := by simpa using fit
    by_cases low : 1000 * (∑ i, (out i).length) < 535*M
    · obtain ⟨A,count,eq⟩ := places out nd H inside hn tall low
      obtain ⟨enough,remaining⟩ := score hn hp fit count paid low
      let copies := splitListVertices out D
      have simple i : (copies i).Nodup := splitListVertices_simple out D i (nd i)
      have legal : localOrderAdmissible false (h+5) copies :=
        ok.split_list_vertices_any (·.fst) (fun {i _ _} => splitListVertices_step (nd i))
      have degree (v : ListVertexBlockIndex out D) :
          (occurrences (fun i => (copies i).toFinset) v).card ≤ D := by
        simpa only [copies,splitListVertices_toFinset] using
          splitVertices_degree (fun i => (out i).toFinset) pos v
      refine regularization_list_frozen_after_kept_vertices copies simple legal hn hp
        dense long (by decide) A enough rowFit
        (fun i => (splitListVertices_length out D i).trans_le (len i)) degree
        ((sum_congr rfl fun i _ => splitListVertices_length out D i).trans_le upper) ?_
      unfold copies D
      erw [eq,Fintype.card_fin]
      norm_num only [Nat.cast_ofNat]
      exact remaining
    have cost : (535/1000:ℝ)*M ≤ ((∑ i, (out i).length : ℕ):ℝ) := by
      have e : 535*(M:ℝ) ≤ 1000*((∑ i, (out i).length : ℕ):ℝ) := by
        exact_mod_cast le_of_not_gt low
      linarith
    exact regularization_list_frozen_full_of_width_capped_rows out nd ok hn hp tall long
      (by decide) rowFit len upper cost (by norm_num)
  obtain ⟨v,hv,q,hq,out,nd,good,keep,cap,caps⟩ :=
    regularization_list_frozen_low_mass_at_cutoff (h+5) rows ss free.halfFree (by omega)
      hn hp dense long (by change M ≤ _;omega)
  exact ⟨v,hv,q,hq,out,nd,good,by omega,cap,caps⟩

end OnlineReachabilityPreservers.Detour.Dune
