import OnlineReachabilityPreservers.ZoneIrisTags

/-! Form disjoint pieces of controlled width with both score tests. -/

set_option autoImplicit false
namespace OnlineReachabilityPreservers.EightRanks
open Finset Detour
open SevenRanks (Base Test Last score score_ge Saved apart)
local notation "Before" => SourceAudit.BeforeIn
variable {n p : ℕ} {rows kept : Fin p → List (Fin n)}
  {P A B C D E R S : Fin p} {x y z u v w t : Fin n}

open SevenRanks (cells level Mixed Avoid mem fiber)
open WindowPair
variable {W m c : ℕ}

theorem Core.localPack (h : Core rows kept)
    (pack : Mixed (cells rows kept P) (level rows kept (Arc rows) P)
      (level rows kept (Early rows) P) W m c) :
    ∃ q, q*W ≤ c + 2*m ∧ ∃ pieces : Fin q → List (Fin n),
      (∀ i, (pieces i).Sublist (kept P)) ∧
      (∀ ⦃i j x⦄, i ≠ j → x ∈ pieces i → x ∈ pieces j → False) ∧
      (∀ i, (pieces i).length ≤ W) ∧ m ≤ 100 * ∑ i, (pieces i).length ∧
      (∑ i, (pieces i).length) ≤ (kept P).length ∧
      Avoid rows pieces (fun _ => P) (Arc rows) ∧ Avoid rows pieces (fun _ => P) (Early rows) := by
  obtain ⟨q,fit,s,part,paid,tag,bound,width,arc,early⟩ := pack
  let pieces (i : Fin q) := fiber rows kept P s tag i.val
  have total : (∑ i, (pieces i).length) = s.card := by
    have map : Set.MapsTo tag ↑s ↑(range q) := fun i hi => mem_range.mpr (bound i hi)
    calc
      _ = ∑ i : Fin q, (s.filter fun x => tag x = i.val).card :=
        sum_congr rfl fun i _ => length h part tag i.val
      _ = ∑ i ∈ range q, (s.filter fun x => tag x = i).card :=
        Fin.sum_univ_eq_sum_range (fun i => (s.filter fun x => tag x = i).card) q
      _ = s.card := (card_eq_sum_card_fiberwise map).symm
  refine ⟨q,fit,pieces,fun i => List.filter_sublist,?_,
    fun i => (length h part tag i.val).trans_le (width i.val),by rwa [total],
    total.trans_le ((card_le_card part).trans_eq (h.count P)),?_,?_⟩
  · intro i j x ne hi hj
    exact ne (Fin.ext ((mem.mp hi).2.2.symm.trans (mem.mp hj).2.2))
  · intro i j ne _ x y z hx hy hz lo up
    exact ne (Fin.ext (same h (fun _ _ _ _ e => e.1) arc hx hy hz lo up))
  intro i j ne _ x y z hx hy hz lo up
  exact ne (Fin.ext (same h (fun _ _ _ _ e => e.1) early hx hy hz lo up))

end OnlineReachabilityPreservers.EightRanks
