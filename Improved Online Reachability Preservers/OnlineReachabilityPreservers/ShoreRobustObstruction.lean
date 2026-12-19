import OnlineReachabilityPreservers.ShoreRobustCleaning
import OnlineReachabilityPreservers.RowBandBoundary
/-! On the maximizers below, fewer than a quarter of the original positions
can be marked and lack robust arms, for any marking of a linear restriction
at a positive bin width admitting the prescribed label bound. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Shore
open Finset HalfCrossing Comparison RowBand
local notation "Before" => SourceAudit.BeforeIn
variable {n p g b q h r : ℕ} {paths src rows : Family n p}

open scoped Classical in
noncomputable def robustMass (src rows : Family n p) (W g q h : ℕ) :=
  ∑ i, ((rows i).toFinset.filter (Robust src rows W g q h i)).card

theorem robust_share (nd : ∀ i, (rows i).Nodup) (W g q h : ℕ) :
    robustMass src rows W g q h + weakMass src rows W g q h = mass rows := by
  classical
  unfold robustMass weakMass mass
  rw [← sum_add_distrib]
  exact sum_congr rfl fun i _ =>
    (card_filter_add_card_filter_not ..).trans (List.toFinset_card_of_nodup (nd i))

def Forced (paths : Family n p) (b q h r : ℕ) :=
  ∀ src rows : Family n p, (∀ i, (src i).Sublist (paths i)) →
    Unique src → (∀ i, (rows i).Sublist (src i)) →
    ∀ g, 0 < g → BinLabels src rows (mass paths/p) g b →
      r * mass rows < mass paths + r * robustMass src rows (mass paths/p) g q h

theorem forced_of_failure (ss : ∀ i, (paths i).Nodup) (free : HalfBridgeFree (Before paths) 6)
    (hp : 0 < p) (long : p ≤ mass paths) (pb : 0 < b) (pq : 0 < q)
    (fail : ¬ Flat n p 6 (mass paths) (Crest.fee (robustCost b q h r))) :
    Forced paths b q h r := by
  intro src rows sub one part g _ labels
  have ok : HalfBridgeFree (Before src) 6 :=
    localOrderAdmissible_of_sublist (half:=true) ss sub free
  have cap : mass src ≤ mass paths := sum_le_sum fun i _ => (sub i).length_le
  have few : r * weakMass src rows (mass paths/p) g q h < mass paths :=
    lt_of_not_ge fun many => fail (robust_flat (fun i => (sub i).nodup (ss i))
      ok one hp long cap part labels pb pq many)
  have split := robust_share (src:=src) (fun i => ((part i).trans (sub i)).nodup (ss i))
    (mass paths/p) g q h
  exact (congrArg (r * ·) split.symm).trans_lt (by rw [mul_add,add_comm]; omega)

theorem robust_obstruction (pg : 0 < g) (pq : 0 < q) (h C : ℕ)
    (no : ¬ ∃ L, Literal 6 L) :
    ∃ n p, 0 < n ∧ 0 < p ∧ ∃ paths : Family n p, LiteralHalf 6 paths ∧
      HalfMaximum n p 6 (mass paths) ∧ ¬ Flat n p 6 (mass paths) C ∧
      Forced paths g q h 4 ∧ ∃ src : Family n p, (∀ i, (src i).Sublist (paths i)) ∧
        Unique src ∧ mass paths ≤ 2*mass src ∧
        mass paths < 4 * robustMass src src (mass paths/p) g q h := by
  obtain ⟨n,p,hn,hp,paths,lit,top,hard,fail⟩ := RowBand.obstruction
    (by decide : 6 ≤ 6) (by decide) (by decide : 0 < 1) 1
    (max C (Crest.fee (robustCost g q h 4))) no
  have ss i := (lit.2.1 i).2
  have long : p ≤ mass paths := by have := hard.1.1; omega
  have forced := forced_of_failure ss lit.2.2 hp long pg pq (h:=h) (r:=4)
    (fun easy => fail (easy.weaken (le_max_right ..)))
  obtain ⟨src,sub,one,_,_,share⟩ := prune_ordered_indices ss (by decide : 3 ≤ 6) lit.2.2
  have half : mass paths ≤ 2*mass src := by unfold mass; exact_mod_cast share
  have high := forced src src sub one (fun _ => List.Sublist.refl _)
    g pg (BinLabels.all _ _ _ pg)
  exact ⟨n,p,hn,hp,paths,lit,top,fun easy => fail (easy.weaken (le_max_left ..)),
    forced,src,sub,one,half,by omega⟩

end OnlineReachabilityPreservers.Shore
