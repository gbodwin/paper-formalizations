import OnlineReachabilityPreservers.RiverObstruction

/-! Failure forces marked positions that are also the landing of a
crossing from a later block, and many disjoint pairs with two crossings. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.River
open Finset
local notation "Before" => SourceAudit.BeforeIn
variable {n p W M : ℕ} {rows : Fin p → List (Fin n)}

/-- An incidence at which some three-step crossing lands. -/
def Landing (rows : Fin p → List (Fin n)) (W : ℕ) (x : Fin n) (P : Fin p) : Prop :=
  ∃ u C D R, Before rows P x u ∧ (rows P).idxOf x/W < (rows P).idxOf u/W ∧
    EightReturn rows P u x C D R

noncomputable def both (rows : Fin p → List (Fin n)) (W : ℕ) (x : Fin n) : Finset (Fin p) := by
  classical
  exact (column rows W x).filter (Landing rows W x)

noncomputable def overlap (rows : Fin p → List (Fin n)) (W : ℕ) : ℕ :=
  ∑ x, (both rows W x).card

theorem DoubleTurn.landing {i P : Fin p} {x : Fin n} (edge : DoubleTurn rows W x i P)
    (h : i ∈ column rows W x) : Landing rows W x P := by
  obtain ⟨z,B,C,D,ret,lt⟩ := (mem_column.mp h).2
  obtain ⟨_,u,tu,far,rev⟩ := edge z B C D ret lt
  exact ⟨u,C,D,i,tu,far,rev⟩

theorem double_clean (ss : ∀ i, (rows i).Nodup) (meet : LinearMeet rows)
    (safe : NoDirectedComparisonTriangle rows) (free : BridgeFree (Before rows) 8)
    (hn : 0 < n) (hp : 0 < p) (dense : 8*n ≤ M) (long : 8*p ≤ M)
    (upper : (∑ i, (rows i).length) ≤ M) (S : Fin n → Finset (Fin p))
    (part : ∀ x, S x ⊆ column rows (4*M/p) x)
    (avoid : ∀ x, ∀ i ∈ S x, ∀ P ∈ S x, P ≠ i → ¬ DoubleTurn rows (4*M/p) x i P)
    (share : 97*M ≤ 300*∑ x, (S x).card) : Result n p M := by
  classical
  let W := 4*M/p
  have pos : 0 < W := Nat.div_pos (by omega) hp
  let T (i : Fin p) := univ.filter fun x => i ∈ S x
  have mem (i x) : x ∈ T i ↔ i ∈ S x := by simp [T]
  have hit (i x) (on : x ∈ T i) := mem_column.mp (part x ((mem i x).mp on))
  have sub (i) : T i ⊆ (rows i).toFinset := fun x on => List.mem_toFinset.mpr (hit i x on).1
  have total : (∑ i, (T i).card) = ∑ x, (S x).card := by
    simp only [T,card_filter]
    rw [sum_comm]
    simp
  obtain ⟨A,fit,pieces,nd,legal,width,mass⟩ := remainder_double ss meet safe free sub
    (fun i x on => (hit i x on).2)
    (fun i x on j live => avoid x i ((mem i x).mp on) j ((mem j x).mp live)) pos upper
  have cap : (∑ j, (pieces j).length) ≤ M := by
    rw [mass]
    apply le_trans _ upper
    exact sum_le_sum fun i _ => (card_le_card (sub i)).trans_eq (List.toFinset_card_of_nodup (ss i))
  exact clean pieces nd legal hn hp dense long (by simpa only [Fintype.card_coe] using fit)
    width cap (by rw [mass,total];exact share)

end OnlineReachabilityPreservers.River
