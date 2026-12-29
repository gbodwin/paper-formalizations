import BodwinFlics.LiftedCycles
import BodwinFlics.ChordUniqueness
import BodwinFlics.Survival
/-! §2.3, Lemma 14. Bound the expected number of actual short lifted
cycles containing a prescribed non-SC edge, with denominators cleared. -/
namespace BodwinFlics
open SimpleGraph LightSpanners VFTSpanners Finset
attribute [local instance] Classical.propDecidable
variable {n N k s c d : ℕ} {F : SimpleGraph (Fin n)} {u v : Fin n}
  (h : 4*(k*s)*n ≤ N) (ω : Experiment n k s)

set_option maxHeartbeats 650000 in
theorem actual_count (hk : 2 ≤ k) (hs : 3 ≤ s) (hg : HighGirth F (2*k-1))
    (e : F.Adj u v) (c : ℕ) :
    (liftedCycles h ω e c).card ≤
      (deleted (fun q : ↥(cyclesThrough e (2*k+2*c)) => shortJoins k c s q.val) ω).card := by
  let A := ↥(liftedCycles h ω e c)
  let B := ↥(cyclesThrough e (2*k+2*c))
  let bad : B → Finset (Experiment n k s) := fun q => shortJoins k c s q.val
  have proj (p : A) : ∃ q : B,
      q.val.edges.map (liftEdge h ω) = p.val.edges.filter (· ∈ chordsOf h ω F) ∧
      ω ∈ bad q := by
    obtain ⟨_,hp,hlen,hw⟩ := mem_filter.mp p.property
    exact projection_of_complement h ω hs hg e p.val hp.isTrail.edges_nodup hlen hw
  choose f hf using proj
  let j : A → ↥(deleted bad ω) := fun p =>
    ⟨f p,mem_filter.mpr ⟨mem_univ _,(hf p).2⟩⟩
  have hn : 2 ≤ n := by
    have := e.ne
    omega
  have hb : 0 < k*s := by positivity
  have hsize : 6*(k*s) < N := by
    have := Nat.mul_le_mul_left (4*(k*s)) hn
    omega
  have hj : Function.Injective j := by
    intro p q he
    have heq : f p = f q := congrArg Subtype.val he
    obtain ⟨_,hp,_,hwp⟩ := mem_filter.mp p.property
    obtain ⟨_,hq,_,hwq⟩ := mem_filter.mp q.property
    apply Subtype.ext
    apply chords_determine h ω F (by omega) hsize p.val q.val
      ((Walk.cons_isCycle_iff _ _).mp hp).1 ((Walk.cons_isCycle_iff _ _).mp hq).1
      (short_length h ω hs p.val hwp) (short_length h ω hs q.val hwq)
    rw [← (hf p).1,← (hf q).1,heq]
  simpa only [A,B,bad,Fintype.card_coe] using Fintype.card_le_of_injective j hj

theorem lemma14 (hk : 2 ≤ k) (hs : 3 ≤ s) (hg : HighGirth F (2*k-1))
    (hd : ∀ i, F.degree i ≤ d) (e : F.Adj u v)
    (hcut : 4^(c+1) * (d^(2*c+1)*n) * 8^(2*k+2*c) ≤
      (2*k+2*c).factorial * s^(2*k+2*c)) :
    4^(c+1) * (∑ ω : Experiment n k s, (liftedCycles h ω e c).card) ≤
      Fintype.card (Experiment n k s) := by
  have hcount := sum_le_sum (s := (univ : Finset (Experiment n k s)))
    (fun ω _ => actual_count h ω hk hs hg e c)
  rw [deleted_sum] at hcount
  exact (Nat.mul_le_mul_left _ hcount).trans (lemma14_cycles hk (by omega) hg hd e hcut)

end BodwinFlics
