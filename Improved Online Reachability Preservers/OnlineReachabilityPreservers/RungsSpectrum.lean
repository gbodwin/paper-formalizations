import OnlineReachabilityPreservers.RungsCriterion

/-! Count only exponents actually attained on the marked incidences. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Rungs
open Finset Comparison Crest
local notation "Before" => SourceAudit.BeforeIn
variable {n p t q : ℕ} {rows kept : Family n p} {S : Finset (Cell n p)}

noncomputable def spectrum (kept : Family n p) (L q : ℕ) (S : Finset (Cell n p)) :=
  (S.image (score kept L)).filter (q < ·)

def cutoff (q m : ℕ) := max q (Nat.sqrt m + 1)

theorem cutoff_pos (q m : ℕ) : 0 < cutoff q m :=
  (Nat.succ_pos _).trans_le (le_max_right ..)

/-- The threshold may ignore all levels up to q. -/
theorem sparse (r : Repair rows kept) (on : S ⊆ pieceIncidences kept univ)
    (amount : mass rows ≤ 20*S.card) (low : q ≤ t)
    (few : (spectrum kept (mass rows/p) q S).card < t*t) : ¬ Obstructed rows t := by
  intro bad
  have big := ((bad kept r).2 S on amount).distinct
  exact few.not_ge (big.trans (card_le_card
    (fun _ h => mem_filter.mpr ⟨(mem_filter.mp h).1,low.trans_lt (mem_filter.mp h).2⟩)))

theorem sparse_cutoff (r : Repair rows kept) (on : S ⊆ pieceIncidences kept univ)
    (amount : mass rows ≤ 20*S.card) (q : ℕ) :
    ¬ Obstructed rows (cutoff q (spectrum kept (mass rows/p) q S).card) := by
  refine sparse r on amount (le_max_left ..) ?_
  exact (Nat.lt_succ_sqrt _).trans_le (Nat.mul_le_mul (le_max_right ..) (le_max_right ..))

theorem range_bound (nd : ∀ i, (kept i).Nodup) (L : ℕ) (S : Finset (Cell n p)) :
    (spectrum kept L 0 S).card ≤ Nat.log 2 (n/L) := by
  let D := Nat.log 2 (n/L)
  have sub : spectrum kept L 0 S ⊆ Ioc 0 D := by
    intro g mem
    obtain ⟨inside,pos⟩ := mem_filter.mp mem
    obtain ⟨⟨i,x⟩,hit,rfl⟩ := mem_image.mp inside
    have len : (kept i).length ≤ n := by
      rw [← List.toFinset_card_of_nodup (nd i)]
      simpa using card_le_univ (kept i).toFinset
    have le := bounded kept L (fiber S) i _ (mem_image.mpr ⟨x,fiber_mem.mpr hit,rfl⟩)
    exact mem_Ioc.mpr ⟨pos,le.trans (Nat.log_mono_right (Nat.div_le_div_right len))⟩
  exact (card_le_card sub).trans (by simp [D])

theorem supplied (ss : ∀ i, (rows i).Nodup) (ok : HalfBridgeFree (Before rows) 6) :
    ∃ kept, Repair rows kept ∧ mass rows ≤ 20*(pieceIncidences kept univ).card := by
  obtain ⟨out,w,amount⟩ := repair ss ok
  refine ⟨out,w,?_⟩
  rw [pieceIncidences_card (fun i => (w.sub i).nodup (ss i))]
  exact amount.trans (Nat.mul_le_mul_right _ (by decide))

end OnlineReachabilityPreservers.Rungs
