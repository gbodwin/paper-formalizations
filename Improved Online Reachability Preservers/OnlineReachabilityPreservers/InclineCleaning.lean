import OnlineReachabilityPreservers.InclineAssemble
import OnlineReachabilityPreservers.OutputAverageDistinctCleaning

/-! A sufficient test at half cutoff six using a simultaneous core
of descending and ascending chains on each repaired row. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Incline
open Finset
local notation "Before" => SourceAudit.BeforeIn
variable {n p h : ℕ} {rows u : Fin p → List (Fin n)}

abbrev mass (u : Fin p → List (Fin n)) := ∑ i, (u i).length

def Repair (rows u : Fin p → List (Fin n)) : Prop :=
  (∀ i, (u i).Sublist (rows i)) ∧
  (∀ ⦃i j x y⦄, i ≠ j → x ∈ u i → x ∈ u j → y ∈ u i → y ∈ u j → x = y) ∧
  (∀ P z B, ¬ SharedDeparture u P z B) ∧
  mass rows + (univ.filter fun i => rows i ≠ []).card ≤ 10 * mass u

theorem repair (nd : ∀ i, (rows i).Nodup) (free : HalfBridgeFree (Before rows) 6) :
    ∃ u, Repair rows u := by
  obtain ⟨u,sub,_,_,unique,pay,safe⟩ := exists_half_six_row_endpoint_repair rows nd free
  exact ⟨u,sub,unique,safe,pay⟩

def loss (h : ℕ) :=
  max (768000*(4*(10*(5*(20*3)))*6*(10*(5*(20*3)))*6))
    (768000*(factor h*(4*(3*factor h))))

theorem indexed (nd : ∀ i, (rows i).Nodup) (free : HalfBridgeFree (Before rows) 6)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ mass rows) (long : p ≤ mass rows) (ph : 0 < h)
    (rep : Repair rows u) (small : ¬ Large u (mass rows/p) h (mass rows)) :
    Result n p (mass rows) (loss h) := by
  obtain ⟨sub,unique,safe,pay⟩ := rep
  have ss (i) := (sub i).nodup (nd i)
  have ok : HalfBridgeFree (Before u) 6 := localOrderAdmissible_of_sublist (half := true) nd sub free
  have upper : mass u ≤ mass rows := sum_le_sum fun i _ => (sub i).length_le
  let L := mass rows/p
  by_cases enough : mass rows ≤ 20*∑ i, (compatibleRowEndpoints u i L).card
  · obtain ⟨v,hv,q,hq,out,valid,legal,lo,hi,caps⟩ :=
      regularization_list_output_average_half_six_of_compatible_endpoints rows nd free hn hp dense long
        (by decide : 0 < 20) ⟨u,sub,unique,safe,pay,upper.trans enough⟩
    exact ⟨v,hv,q,hq,out,valid,legal,lo.trans (Nat.mul_le_mul_right _ (le_max_left ..)),hi,caps⟩
  have split : (∑ i, (mixed u i L).card) + (∑ i, (compatibleRowEndpoints u i L).card) = mass u := by
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    have part : compatibleRowEndpoints u i L ⊆ (u i).toFinset := filter_subset ..
    exact (card_sdiff_add_card_eq_card part).trans (List.toFinset_card_of_nodup (ss i))
  have many : mass rows ≤ 20*∑ i, (mixed u i L).card := by omega
  obtain ⟨v,hv,q,hq,out,valid,legal,lo,hi,caps⟩ :=
    assemble ss ok unique safe ph hn hp dense long upper many small
  exact ⟨v,hv,q,hq,out,valid,legal,lo.trans (Nat.mul_le_mul_right _ (le_max_right ..)),hi,caps⟩

theorem failure (nd : ∀ i, (rows i).Nodup) (free : HalfBridgeFree (Before rows) 6)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ mass rows) (long : p ≤ mass rows) (ph : 0 < h)
    (bad : ¬ Result n p (mass rows) (loss h)) (rep : Repair rows u) :
    Large u (mass rows/p) h (mass rows) :=
  Classical.byContradiction fun small => bad (indexed nd free hn hp dense long ph rep small)

theorem literal (distinct : Function.Injective rows) (valid : ∀ i, rows i ≠ [] ∧ (rows i).Nodup)
    (free : HalfBridgeFree (Before rows) 6) (hn : 0 < n) (hp : 0 < p)
    (dense : n ≤ mass rows) (ph : 0 < h) (rep : Repair rows u)
    (small : ¬ Large u (mass rows/p) h (mass rows)) :
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      Function.Injective clean ∧ (∀ i, clean i ≠ [] ∧ (clean i).Nodup) ∧
      HalfBridgeFree (Before clean) 6 ∧
      mass rows ≤ (18*loss h)*mass clean ∧ mass clean ≤ mass rows ∧ listOutputAverageCaps clean := by
  obtain ⟨v,hv,q,hq,out,inj,ne,nd,ok,lo,hi,caps⟩ :=
    regularization_list_output_average_distinct_of_indexed_with_retention (half := true)
      (retention := loss h) rows distinct (fun i => (valid i).1)
      (fun i => (valid i).2) free (by decide) hn hp dense
      (fun long => indexed (fun i => (valid i).2) free hn hp dense long ph rep small)
  exact ⟨v,hv,q,hq,out,inj,fun i => ⟨ne i,nd i⟩,ok,lo,hi,caps⟩

end OnlineReachabilityPreservers.Incline
