import OnlineReachabilityPreservers.RungsSpectrum
import OnlineReachabilityPreservers.HalfSixSqrt

/-! One choice of parameter compares with every repair and every large set of marks. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Rungs
open Finset Comparison Crest
local notation "Before" => SourceAudit.BeforeIn
variable {n p t : ℕ} {rows : Family n p}

structure Best (rows : Family n p) (t : ℕ) : Prop where
  positive : 0 < t
  works : ¬ Obstructed rows t
  minimal : ∀ u, 0 < u → ¬ Obstructed rows u → t ≤ u

theorem best_exists (ss : ∀ i, (rows i).Nodup) (ok : HalfBridgeFree (Before rows) 6) :
    ∃ t, Best rows t := by
  classical
  have exists_t : ∃ t, 0 < t ∧ ¬ Obstructed rows t := by
    obtain ⟨kept,r,big⟩ := supplied ss ok
    exact ⟨_,cutoff_pos ..,sparse_cutoff r (subset_refl _) big 0⟩
  exact ⟨_,(Nat.find_spec exists_t).1,(Nat.find_spec exists_t).2,
    fun _ pos test => Nat.find_min' exists_t ⟨pos,test⟩⟩

theorem Best.compare (b : Best rows t) (kept : Family n p) (r : Repair rows kept)
    (S : Finset (Cell n p)) (on : S ⊆ pieceIncidences kept univ)
    (amount : mass rows ≤ 20*S.card) (q : ℕ) :
    t ≤ cutoff q (spectrum kept (mass rows/p) q S).card :=
  b.minimal _ (cutoff_pos ..) (sparse_cutoff r on amount q)

theorem Best.ambient (b : Best rows t) (ss : ∀ i, (rows i).Nodup)
    (ok : HalfBridgeFree (Before rows) 6) :
    t ≤ Nat.sqrt (Nat.log 2 (n/(mass rows/p))) + 1 := by
  obtain ⟨kept,r,big⟩ := supplied ss ok
  have estimate := b.compare kept r _ (subset_refl _) big 0
  rw [cutoff,max_eq_right (Nat.zero_le _)] at estimate
  exact estimate.trans (Nat.succ_le_succ (Nat.sqrt_le_sqrt
    (range_bound (fun i => (r.sub i).nodup (ss i)) _ _)))

theorem Best.improvement (b : Best rows t) (ss : ∀ i, (rows i).Nodup)
    (ok : HalfBridgeFree (Before rows) 6) :
    605 * loss t < halfSixSqrtLoss n p (mass rows) := by
  have := b.ambient ss ok
  have := b.positive
  unfold loss halfSixSqrtLoss
  dsimp
  omega

theorem uniform (ss : ∀ i, (rows i).Nodup) (ok : HalfBridgeFree (Before rows) 6)
    (hn : 0 < n) (hp : 0 < p) (pos : 0 < mass rows) :
    ∃ t, Best rows t ∧ 605 * loss t < halfSixSqrtLoss n p (mass rows) ∧
      RowBand.Clean n p 6 (mass rows) (loss t) := by
  obtain ⟨u,b⟩ := best_exists ss ok
  exact ⟨u,b,b.improvement ss ok,indexed ss ok hn hp pos b.positive b.works⟩

theorem distinct (valid : LiteralHalf 6 rows) (hn : 0 < n) (hp : 0 < p)
    (dense : n ≤ mass rows) :
    ∃ t, Best rows t ∧ 605 * loss t < halfSixSqrtLoss n p (mass rows) ∧
    ∃ v ≤ n, ∃ l ≤ p, ∃ out : Family v l, LiteralHalf 6 out ∧
      mass rows ≤ (18*loss t)*mass out ∧ mass out ≤ mass rows ∧ listOutputAverageCaps out := by
  have nd (i) := (valid.2.1 i).2
  obtain ⟨u,b⟩ := best_exists nd valid.2.2
  exact ⟨u,b,b.improvement nd valid.2.2,literal valid hn hp dense b.positive b.works⟩


/-- If constant retention fails at six, the earlier tests and the new
packing obstruction hold simultaneously on an exact maximum. -/
theorem obstruction (b h : ℕ) (pb : 0 < b) (ph : 0 < h) (r m C : ℕ) (ht : 0 < t)
    (no : ¬ ∃ L, RowBand.Literal 6 L) :
    ∃ n p, 0 < n ∧ 0 < p ∧ ∃ rows : Family n p, LiteralHalf 6 rows ∧
      HalfMaximum n p 6 (mass rows) ∧ RowBand.Hard rows 6 b r ∧
      Cove.Persistent rows 6 b r ∧ Crest.Persistent rows 6 r h m ∧
      Obstructed rows t ∧ ¬ RowBand.Flat n p 6 (mass rows) C := by
  obtain ⟨v,l,hv,hl,src,lit,top,hard,bands,game,bad⟩ :=
    Crest.obstruction (k := 6) (by decide) (by decide) pb ph r m (max C (4*loss t)) no
  have pos : 0 < mass src := lt_of_le_of_lt (Nat.zero_le _) hard.1.1
  have fail : ¬ RowBand.Clean v l 6 (mass src) (loss t) :=
    fun clean => bad ((clean.flat pos).weaken (le_max_right ..))
  exact ⟨v,l,hv,hl,src,lit,top,hard,bands,game,
    failure (fun i => (lit.2.1 i).2) lit.2.2 hv hl pos ht fail,
    fun f => bad (f.weaken (le_max_left ..))⟩

end OnlineReachabilityPreservers.Rungs
