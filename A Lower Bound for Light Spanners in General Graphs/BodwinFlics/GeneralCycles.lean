import BodwinFlics.Construction
import BodwinFlics.Expected
import BodwinFlics.Bipartition

/-! §2.4. For general k the relevant indices satisfy c ≤ ⌊k/s⌋.
No independence between cycles is required. -/
namespace BodwinFlics
open SimpleGraph LightSpanners VFTSpanners Finset
attribute [local instance] Classical.propDecidable
variable {n N k s c d : ℕ} {F : SimpleGraph (Fin n)} {u v : Fin n}

theorem general_projection (hs : 3 ≤ s) (hg : HighGirth F (2*k-1)) (hb : ∃ b, TwoColored F b)
    (h : 4*(k*s)*n ≤ N) (ω : Experiment n k s) (e : F.Adj u v)
    (he : Threatened (chordsOf h ω F) s (threshold k s) (liftEdge h ω s(u,v))) :
    ∃ c ≤ k/s, ω ∈ cycleEvents k c s e := by
  obtain ⟨a,p,hp,he,hcost⟩ := he
  have hs' : 1 ≤ (s:ℝ) := by exact_mod_cast (show 1 ≤ s by omega)
  obtain ⟨q,hq,_,hstep⟩ := project_cycle h ω hs' e p hp he (hcost.trans (threshold_cap hs k))
  have hw := hstep.trans hcost
  rw [threshold_mul k (by omega)] at hw
  have hnat : steps ω q u v + (Walk.cons e q).length*s ≤ 2*k+2*k*s := by exact_mod_cast hw
  have hlow := circuit_lower hg hq
  obtain ⟨b,hb⟩ := hb
  have hev := (same_side hb (Walk.cons e q)).mp rfl
  let c := ((Walk.cons e q).length - 2*k)/2
  have hlen : (Walk.cons e q).length = 2*k+2*c := by unfold c; omega
  rw [hlen,add_mul] at hnat
  have hgap : 2*c*s + steps ω q u v ≤ 2*k := by omega
  have hc : c ≤ k/s := (Nat.le_div_iff_mul_le (by omega)).mpr (by nlinarith)
  have hshort : (Walk.cons e q).length < 4*k := by
    have := Nat.mul_le_mul_left (2*c) hs
    omega
  have hsimple := circuit_short hg e q hq hshort
  rw [Walk.length_cons] at hlen
  refine ⟨c,hc,mem_biUnion.mpr ⟨⟨q,mem_filter.mpr
    ⟨mem_finsetWalkLength_iff.mpr (by omega),hsimple⟩⟩,mem_univ _,?_⟩⟩
  exact mem_filter.mpr ⟨mem_univ _,hgap⟩

def Cutoffs (k s n d : ℕ) : Prop :=
  ∀ c ≤ k/s, 4^(c+1) * (d^(2*c+1)*n) * 8^(2*k+2*c) ≤
    (2*k+2*c).factorial * s^(2*k+2*c)

theorem general_deletions (hk : 2 ≤ k) (hs : 3 ≤ s) (hg : HighGirth F (2*k-1))
    (hb : ∃ b, TwoColored F b) (hd : ∀ v, F.degree v ≤ d)
    (hcut : Cutoffs k s n d) (h : 4*(k*s)*n ≤ N)
    (e : Sym2 (Fin n)) (he : e ∈ F.edgeFinset) :
    2 * (lost F h e).card ≤ Fintype.card (Experiment n k s) := by
  revert he
  refine Sym2.inductionOn e ?_
  intro u v he
  have hadj : F.Adj u v := (mem_edgeSet _).mp (mem_edgeFinset.mp he)
  have hsub : lost F h s(u,v) ⊆ (range (k/s+1)).biUnion (fun c => cycleEvents k c s hadj) := by
    intro ω hω
    obtain ⟨i,hi,hh⟩ := general_projection hs hg hb h ω hadj (mem_filter.mp hω).2
    exact mem_biUnion.mpr ⟨i,mem_range.mpr (Nat.lt_succ_of_le hi),hh⟩
  exact (Nat.mul_le_mul_left _ (card_le_card hsub)).trans
    (at_most_half _ _ (fun i hi => cycleEvents_bound hk (by omega) hg hd hadj
      (hcut i (by omega))))

theorem expected_all (hk : 2 ≤ k) (hs : 3 ≤ s) (hg : HighGirth F (2*k-1))
    (hd : ∀ v, F.degree v ≤ d) (hcut : Cutoffs k s n d) (h : 4*(k*s)*n ≤ N)
    (e : F.Adj u v) :
    2 * (∑ c ∈ range (k/s+1), ∑ ω : Experiment n k s,
      (liftedCycles h ω e c).card) ≤ Fintype.card (Experiment n k s) := by
  have hh := geometric_count
    (fun c => ∑ ω : Experiment n k s, (liftedCycles h ω e c).card)
    (Fintype.card (Experiment n k s)) 0 (k/s+1)
    (fun i hi => lemma14 h hk hs hg hd e (hcut _ (by omega)))
  simpa only [zero_add,pow_zero,mul_one] using hh

end BodwinFlics
