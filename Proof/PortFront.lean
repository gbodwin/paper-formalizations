import PortCost
namespace LightEFTSpanners.NativeWeighted.Layers.Ports
open Finset Raw Raw.Binary SimpleGraph StoredForestHosts
open scoped NNReal
attribute [local instance] Classical.propDecidable
variable {n m N q : ℕ} {p : Ports n m N} {G : Graph (Fin n) (Fin m)} {A : Ids m}
variable {w : Fin m → ℝ≥0} {xs : List (Row N)}

def bank (p : Ports n m N) (A : Ids m) (ys : Hosts.Forests N (q+1)) (i : Fin (q+1)) :=
  p.down A (StoredSample.edgeSet (ys i))

theorem covers (h : Layout p G A q) {Q : SimpleGraph (Fin N)} (hq : Q ≤ p.up A)
    {ys : Hosts.Forests N (q+1)} (ht : CorrectedVoting.Packing (p.up A) Q (family ys)) :
    Cover G A (p.down A Q.edgeFinset) q (p.bank A ys) := by
  have heq (i : Fin (q+1)) : p.bank A ys i = p.down A (family ys i).edgeFinset := by
    ext e
    rw [bank,down,down,mem_filter,mem_filter,mem_edgeFinset]
    simp only [family,ExecutableVoting.graph,LightSpanners.mem_edgeGraph]
    exact and_congr_right fun he => (and_iff_left (outside h he)).symm
  refine ⟨fun e he => Set.mem_toFinset.mpr (h.link e he).edge_mem,filter_subset _ _,?_,?_,?_⟩
  · intro i e he
    rw [heq] at he
    obtain ⟨ha,hk⟩ := mem_filter.mp he
    exact mem_filter.mpr ⟨ha,mem_edgeFinset.mpr (edgeSet_mono (ht.forest i).1 (mem_edgeFinset.mp hk))⟩
  · intro e
    apply le_trans _ (ht.load (p.key e))
    have hd : (fun a b : Fin m => Classical.propDecidable (a = b)) = (inferInstance : DecidableEq (Fin m)) := Subsingleton.elim _ _
    rw [hd]
    apply card_le_card
    intro i hi
    have hm := ((@mem_filter _ _ _ _ _).mp hi).2
    rw [heq] at hm
    exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hm).2⟩
  · intro i e he hn u v l
    have hn' : ¬ Q.Adj (p.a e) (p.b e) := fun ha => hn (mem_filter.mpr
      ⟨he,mem_edgeFinset.mpr ((Q.mem_edgeSet).mpr ha)⟩)
    have hr := ht.connects _ _ (up_edge h Subset.rfl he) hn' i
    rw [heq]
    rcases (h.link e he).eq_and_eq_or_eq_and_eq l with ⟨hx,hy⟩|⟨hx,hy⟩
    · rw [show u = ⟨_,h.all _⟩ from Subtype.ext hx.symm,show v = ⟨_,h.all _⟩ from Subtype.ext hy.symm]
      exact projected h ((ht.forest i).1.trans hq) hr
    · rw [show u = ⟨_,h.all _⟩ from Subtype.ext hy.symm,show v = ⟨_,h.all _⟩ from Subtype.ext hx.symm]
      exact projected h ((ht.forest i).1.trans hq) hr.symm

def actual (N : ℕ) := assemble (SeedMatrix.Meter.machine N)
def prepare (p : Ports n m N) (A : Ids m) (xs : List (Row N)) (q : ℕ) :=
  let z := (actual N).seed xs q
  let y := (actual N).pack xs z.1.1 q
  (p.down A z.1.1, p.bank A y.1, z.2+y.2)

set_option maxHeartbeats 900000 in
theorem prepare_spec :
    ∃ P : Polynomial ℕ, ∀ {n m N q : ℕ} {p : Ports n m N} {G : Graph (Fin n) (Fin m)}
    {A : Ids m} {w : Fin m → ℝ≥0} {xs : List (Row N)}, Layout p G A q → A.Nonempty →
    Valid xs → graph xs = p.up A → Prices p A w (realWeight xs) → q+2 < N →
    let z := p.prepare A xs q
    Cover G A z.1 q z.2.1 ∧
    (totalWeight w z.1 : ℝ) ≤ 6*(minimumPreserverWeight G w A q : ℝ) ∧
    z.2.2 ≤ P.eval (size xs q 1 0 1 0) := by
  obtain ⟨time,P,hc,ht⟩ := assembled_polynomial SeedMatrix.Meter.polynomial_seed
  refine ⟨P,?_⟩
  intro n m N q p G A w xs h ha hv hg hp hn
  obtain ⟨hz,hpack,_,hw⟩ := hc N xs hv q hn
  let Q := LightSpanners.edgeGraph ((actual N).seed xs q).1.1
  have hEQ : Q.edgeFinset = ((actual N).seed xs q).1.1 := hz.1
  have hs : Q ≤ p.up A := hg ▸ hz.2.1.1
  rw [hg] at hpack
  refine ⟨?_,?_,hw.trans (ht N xs q q 1 0 1 0 hv)⟩
  · have hzCover := covers h hs hpack
    rw [hEQ] at hzCover
    exact hzCover
  · obtain ⟨B,hB,he,_⟩ := minimumPreserverWeight_attained G w A q
    have hu := up_preserves h hB
    rw [← hg] at hu
    have hz' : LightSpanners.totalWeight Q (realWeight xs) ≤
        2*LightSpanners.totalWeight (p.up B) (realWeight xs) := hz.2.2.2 _ hu
    have h' := up_bound h hp ha hB
    rw [he] at h'
    have hdown := down_bound h hp hs
    rw [hEQ] at hdown
    apply hdown.trans
    apply hz'.trans
    exact (mul_le_mul_of_nonneg_left h' (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring)

end LightEFTSpanners.NativeWeighted.Layers.Ports
