import OnlineReachabilityPreservers.ShortFullCount

/-! If a vertex belongs to five paths but fewer than five have the required
room after it, charge all of its occurrences to those in short tails. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.ShortFull
open Finset Detour Detour.Ledger OnlineReachabilityPreservers.Span
local notation "Before" => SourceAudit.BeforeIn
variable {n p W h L : ℕ} {rows : Fin p → List (Fin n)} {i j c : Fin p} {x y z : Fin n}

open Detour.Fork

theorem total (ss : ∀ i, (rows i).Nodup) :
    (∑ v, (incident rows v).card) = ∑ i, (rows i).length := by
  simpa only [occurrences,incident,List.mem_toFinset,List.toFinset_card_of_nodup (ss _)] using
    sum_occurrences (fun i => (rows i).toFinset)

theorem tail_cost (ss : ∀ i, (rows i).Nodup) (rich : Rich rows 3) (L : ℕ) :
    (∑ i, ((rows i).toFinset.filter fun y => (wideRows rows L y).card < 5).card) ≤
      5 * (p*L) := by
  classical
  let T i := (rows i).take ((rows i).length-L)
  let A i := (rows i).toFinset.filter fun y => (wideRows rows L y).card < 5
  have nt i : (T i).Nodup := (ss i).take
  have each (v) : (occurrences A v).card + 5*(incident T v).card ≤
      5*(incident rows v).card := by
    have sub : incident T v ⊆ incident rows v := by
      intro j hj
      exact mem_filter.mpr ⟨mem_univ _, List.mem_of_mem_take (mem_filter.mp hj).2⟩
    have le := card_le_card sub
    by_cases e : (occurrences A v).Nonempty
    · obtain ⟨j,m⟩ := e
      obtain ⟨hit,small⟩ := mem_filter.mp ((mem_occurrences (marks := A)).mp m)
      have high : 5 ≤ (incident rows v).card := rich (List.mem_toFinset.mp hit)
      have upper : (occurrences A v).card ≤ (incident rows v).card := by
        apply card_le_card
        intro i m
        exact mem_filter.mpr ⟨mem_univ _,List.mem_toFinset.mp (mem_filter.mp ((mem_occurrences (marks := A)).mp m)).1⟩
      change (incident T v).card < 5 at small
      omega
    rw [not_nonempty_iff_eq_empty.mp e,card_empty]
    omega
  have cost := sum_le_sum (s := univ) (fun v _ => each v)
  rw [sum_add_distrib,← mul_sum,← mul_sum,total nt,total ss,sum_occurrences] at cost
  have len : (∑ i, (rows i).length) ≤ (∑ i, (T i).length) + p*L := by
    have g (i) : (rows i).length ≤ (T i).length+L := by
      simp only [T,List.length_take]
      omega
    simpa only [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,smul_eq_mul] using
      sum_le_sum (s := univ) (fun i _ => g i)
  change (∑ i, (A i).card) ≤ _
  omega

theorem starts_bound (ss : ∀ i, (rows i).Nodup) (free : BridgeFree (Before rows) (h+5))
    (rich : Rich rows 3) (W L : ℕ) (space : (∑ i, (rows i).length) ≤ p*W) (pos : 0 < W) :
    Crossing.cost rows W h * L ≤ 2*(h+1)*p^2 + 5*(p*(L+(h+1)))*L := by
  classical
  let A i := (rows i).toFinset.filter fun y => (wideRows rows (L+(h+1)) y).card < 5
  let S i := (Crossing.starts rows W h i).toFinset
  have one (i) : (Crossing.starts rows W h i).length * L ≤
      (h+1)*(((rows i).length/W+1)*p) + (A i).card*L := by
    have h1 := per_row (W := W) (L := L) ss free rich i (S i \ A i) (by
      intro y m
      obtain ⟨hit,miss⟩ := mem_sdiff.mp m
      obtain ⟨on,cross⟩ := Crossing.mem_starts.mp (List.mem_toFinset.mp hit)
      exact ⟨on,cross,le_of_not_gt fun small => miss (mem_filter.mpr ⟨List.mem_toFinset.mpr on,small⟩)⟩)
    have nd : (Crossing.starts rows W h i).Nodup := List.filter_sublist.nodup (ss i)
    have le : (S i).card ≤ (S i \ A i).card + (A i).card := card_le_card_sdiff_add_card
    rw [← List.toFinset_card_of_nodup nd]
    exact (Nat.mul_le_mul_right L le).trans (by rw [add_mul];exact Nat.add_le_add_right h1 _)
  have size : (∑ i, ((rows i).length/W+1)) ≤ 2*p := by
    have t : (∑ i, (rows i).length/W) ≤ p := by
      apply Nat.le_of_mul_le_mul_right _ pos
      rw [sum_mul]
      exact (sum_le_sum (fun _ _ => Nat.div_mul_le_self _ _)).trans space
    rw [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,smul_eq_mul]
    omega
  have bound := sum_le_sum (s := univ) fun i _ => one i
  rw [← sum_mul,sum_add_distrib,← mul_sum,← sum_mul,← sum_mul] at bound
  refine bound.trans (Nat.add_le_add ?_ (Nat.mul_le_mul_right L (tail_cost ss rich _)))
  exact (Nat.mul_le_mul_left (h+1) (Nat.mul_le_mul_right p size)).trans_eq (by ring)

end OnlineReachabilityPreservers.ShortFull
