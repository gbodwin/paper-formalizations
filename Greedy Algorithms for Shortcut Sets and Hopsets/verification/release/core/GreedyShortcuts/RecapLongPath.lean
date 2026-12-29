import GreedyShortcuts.RecapArithmetic
import GreedyShortcuts.WeightedShortcut
import GreedyShortcuts.CanonicalSegments

/-! Graph-level counting for the rounded long-path rule in the Section 2.2
source correction. The count is of pairs above half the stopping target.
This rule chooses a violating path and its window edge. -/
namespace GreedyShortcuts.RecapLongPath

open Finset SimpleGraph DirectedPaths WeightedPaths CanonicalSegments ShortcutWalk RecapArithmetic
open LinearDistancePreservers.ConsistentTiebreaking
open scoped NNReal

variable {V : Type*} [Fintype V] [DecidableEq V]

private theorem minHop_subwalk {F : V → V → Prop} {w : V → V → ℝ≥0} {s t u v : V}
    {p : DWalk s t} (hp : MinHopShortest F w p) {q : DWalk u v} (hq : q.IsSubwalk p) :
    MinHopShortest F w q := by
  have hs := hp.1.subwalk hq
  refine ⟨hs,?_⟩
  intro z hz
  obtain ⟨l,r,rfl⟩ := hq
  have hall := (allowed_append F _ _).mp hp.1.1
  have hprefix := ((allowed_append F _ _).mp hall.1).1
  have hallow := (allowed_append F _ _).mpr
    ⟨(allowed_append F _ _).mpr ⟨hprefix,hz.1⟩,hall.2⟩
  have hcost : cost w ((l.append z).append r) = cost w ((l.append q).append r) := by
    simp only [cost_append,hs.cost_eq hz]
  have hshort : Shortest F w ((l.append z).append r) := by
    refine ⟨hallow,?_⟩
    intro x hx
    rw [hcost]
    exact hp.1.2 x hx
  have hlen := hp.2 _ hshort
  simp only [Walk.length_append] at hlen
  omega

/-- Pairs that still exceed the half-target. The set includes only strict
reachable pairs of the original graph. -/
noncomputable def halfDemands (G : V → V → Prop) (w : V → V → ℝ≥0) (β : ℕ)
    (H : Finset (V × V)) : Finset (V × V) := by
  classical
  exact (candidates G).filter fun d =>
    β < 2 * hopDistance (augment G H) (augmentWeight G w H) d.1 d.2

private theorem halfDemands_antitone (G : V → V → Prop) (w : V → V → ℝ≥0) (β : ℕ)
    {H J : Finset (V × V)} (hH : H ⊆ candidates G) (hJ : J ⊆ candidates G) (hHJ : H ⊆ J) :
    halfDemands G w β J ⊆ halfDemands G w β H := by
  intro d hd
  obtain ⟨hc,hh⟩ := mem_filter.mp hd
  have hmono := hopDistance_augment_mono G w hH hJ hHJ ((mem_candidates G d).mp hc).2
  exact mem_filter.mpr ⟨hc,by omega⟩

def longPathEdge {s t : V} (p : DWalk s t) (β : ℕ) : V × V :=
  edgeAt p (margin β,p.length-margin β)

/-- One insertion from any violating hop-minimal shortest path eliminates
the full prefix-suffix rectangle from the half-target count. -/
theorem longPath_step {G : V → V → Prop} {w : V → V → ℝ≥0} {H : Finset (V × V)}
    (hH : H ⊆ candidates G) (β : ℕ) (hβ : 2 ≤ β)
    {s t : V} (p : DWalk s t) (hp : MinHopShortest (augment G H) (augmentWeight G w H) p)
    (hL : β < p.length) :
    let J := insert (longPathEdge p β) H
    J ⊆ candidates G ∧
      (margin β+1)^2 + (halfDemands G w β J).card ≤ (halfDemands G w β H).card := by
  classical
  let J := insert (longPathEdge p β) H
  have hsep := margin_separated β p.length hβ hL
  have hr : margin β < p.length-margin β := by omega
  have hm : margin β ≤ p.length := hr.le.trans (Nat.sub_le _ _)
  have hcut := edgeAt_mem_candidates hH hp.1.1 hp.isPath hr (Nat.sub_le _ _)
  have hJ : J ⊆ candidates G := insert_subset hcut hH
  refine ⟨hJ,?_⟩
  let indices := (range (margin β+1)).product (Icc (p.length-margin β) p.length)
  let pairs := indices.image (edgeAt p)
  have hcard : pairs.card = (margin β+1)^2 := by
    rw [card_image_of_injOn]
    · exact index_rectangle_card β p.length hβ hL
    · intro a ha b hb he
      have ha' := Finset.mem_product.mp (show a ∈ _ ×ˢ _ from ha)
      have hb' := Finset.mem_product.mp (show b ∈ _ ×ˢ _ from hb)
      have hai := mem_range.mp ha'.1
      have hbi := mem_range.mp hb'.1
      apply Prod.ext
      · exact hp.isPath.getVert_injOn ((Nat.le_of_lt_succ hai).trans hm)
          ((Nat.le_of_lt_succ hbi).trans hm) (congrArg Prod.fst he)
      · exact hp.isPath.getVert_injOn (mem_Icc.mp ha'.2).2 (mem_Icc.mp hb'.2).2
          (congrArg Prod.snd he)
  have hpaid : pairs ⊆ halfDemands G w β H \ halfDemands G w β J := by
    intro d hd
    obtain ⟨⟨i,j⟩,hij,rfl⟩ := mem_image.mp hd
    simp only [indices,product_eq_sprod,mem_product,mem_range,mem_Icc] at hij
    obtain ⟨hi,hj,hjl⟩ := hij
    have hij : i < j := by omega
    let q := segment p i j hij.le
    have hq := minHop_subwalk hp (segment_isSubwalk p i j hij.le)
    have hlen : q.length = j-i := segment_length p hij.le hjl
    have hbefore := hq.length_eq_hopDistance
    rw [hlen] at hbefore
    have hold := rectangle_old_distance β p.length i j hβ hL (by omega) hj
    have hpaid : edgeAt p (i,j) ∈ halfDemands G w β H :=
      mem_filter.mpr ⟨edgeAt_mem_candidates hH hp.1.1 hp.isPath hij hjl,by
        simpa [edgeAt, hbefore] using hold⟩
    let a := margin β-i
    let b := (p.length-margin β)-i
    have hab : a < b := by dsimp [a,b]; omega
    have hb : b ≤ q.length := by dsimp [b]; omega
    have hqa : q.getVert a = p.getVert (margin β) := by
      rw [segment_getVert p hij.le (by omega : a ≤ j-i)]
      congr 1
      dsimp [a]
      omega
    have hqb : q.getVert b = p.getVert (p.length-margin β) := by
      rw [segment_getVert p hij.le (by omega : b ≤ j-i)]
      congr 1
      dsimp [b]
      omega
    have hshort := hop_after_subwalk_state hH hq.1 (segment_isSubwalk q a b hab.le)
      (vertices_ne hq.isPath hab hb)
    rw [segment_length q hab.le hb,hqa,hqb,hlen] at hshort
    have hnew := rectangle_new_distance β p.length i j hβ hL (by omega) hjl
    refine mem_sdiff.mpr ⟨hpaid,?_⟩
    intro hbad
    have hf := (mem_filter.mp hbad).2
    change β < 2 * hopDistance (augment G J) (augmentWeight G w J) (p.getVert i) (p.getVert j) at hf
    change hopDistance (augment G J) (augmentWeight G w J) (p.getVert i) (p.getVert j) + (b-a) ≤ j-i+1 at hshort
    dsimp [a,b] at hshort
    omega
  have hmono := halfDemands_antitone G w β hH hJ (subset_insert _ _)
  have h := card_le_card hpaid
  rw [hcard,card_sdiff_of_subset hmono] at h
  have hc := card_le_card hmono
  change _ + (halfDemands G w β J).card ≤ _
  omega

/-- Every violating pair supplies an actual path for the rounded rule. -/
theorem longPath_step_of_active {G : V → V → Prop} {w : V → V → ℝ≥0} {H : Finset (V × V)}
    (hH : H ⊆ candidates G) (β : ℕ) (hβ : 2 ≤ β) {d : V × V} (hd : d ∈ candidates G)
    (hbad : β < hopDistance (augment G H) (augmentWeight G w H) d.1 d.2) :
    ∃ p : DWalk d.1 d.2,
      MinHopShortest (augment G H) (augmentWeight G w H) p ∧ β < p.length ∧
      let J := insert (longPathEdge p β) H
      J ⊆ candidates G ∧
        (margin β+1)^2 + (halfDemands G w β J).card ≤ (halfDemands G w β H).card := by
  have hreach := reachable_augment G H ((mem_candidates G d).mp hd).2
  let p := minHopPath (augment G H) (augmentWeight G w H) d.1 d.2 hreach
  have hp : MinHopShortest (augment G H) (augmentWeight G w H) p :=
    minHopPath_spec _ _ _ _ hreach
  have hL : β < p.length := hp.length_eq_hopDistance ▸ hbad
  exact ⟨p,hp,hL,longPath_step hH β hβ p hp hL⟩

/-- The rule can choose any hop-minimal shortest path above the target. -/
def LongPathStep (G : V → V → Prop) (w : V → V → ℝ≥0) (β : ℕ)
    (H J : Finset (V × V)) : Prop :=
  ∃ (s t : V) (p : DWalk s t),
    MinHopShortest (augment G H) (augmentWeight G w H) p ∧ β < p.length ∧
      J = insert (longPathEdge p β) H

/-- A reachable pair still exceeds the stopping target. -/
def LongPathActive (G : V → V → Prop) (w : V → V → ℝ≥0) (β : ℕ)
    (H : Finset (V × V)) : Prop :=
  ∃ d ∈ candidates G, β < hopDistance (augment G H) (augmentWeight G w H) d.1 d.2

private theorem exists_legal_step {G : V → V → Prop} {w : V → V → ℝ≥0} {β : ℕ}
    {H : Finset (V × V)} (hH : H ⊆ candidates G) (hβ : 2 ≤ β)
    (hactive : LongPathActive G w β H) : ∃ J, J ⊆ candidates G ∧ LongPathStep G w β H J := by
  obtain ⟨d,hd,hbad⟩ := hactive
  obtain ⟨p,hp,hL,hJ,_⟩ := longPath_step_of_active hH β hβ hd hbad
  exact ⟨_,hJ,d.1,d.2,p,hp,hL,rfl⟩

theorem longPath_exists_step {G : V → V → Prop} {w : V → V → ℝ≥0} {β : ℕ}
    {H : Finset (V × V)} (hH : H ⊆ candidates G) (hβ : 2 ≤ β)
    (hactive : LongPathActive G w β H) : ∃ J, LongPathStep G w β H J := by
  obtain ⟨J,_,hstep⟩ := exists_legal_step hH hβ hactive
  exact ⟨J,hstep⟩

private theorem longPath_prefix (G : V → V → Prop) (w : V → V → ℝ≥0) (β rounds : ℕ)
    (hβ : 2 ≤ β) (H : ℕ → Finset (V × V)) (hinit : H 0 = ∅)
    (hsteps : ∀ i < rounds, LongPathStep G w β (H i) (H (i+1))) :
    H rounds ⊆ candidates G ∧ (H rounds).card ≤ rounds ∧
      rounds*(margin β+1)^2+(halfDemands G w β (H rounds)).card ≤
        (halfDemands G w β (H 0)).card := by
  induction rounds with
  | zero => simp [hinit]
  | succ i ih =>
    obtain ⟨hlegal,hcard,hpaid⟩ := ih (fun j hj => hsteps j (by omega))
    obtain ⟨s,t,p,hp,hL,hEq⟩ := hsteps i (by omega)
    obtain ⟨hlegal',hdrop⟩ := longPath_step hlegal β hβ p hp hL
    rw [hEq]
    refine ⟨hlegal', (card_insert_le _ _).trans (Nat.succ_le_succ hcard), ?_⟩
    rw [Nat.succ_mul]
    omega

/-- Every active prefix of the rounded rule obeys the log-free budget. -/
theorem longPath_rounds_bound (G : V → V → Prop) (w : V → V → ℝ≥0) (β rounds : ℕ)
    (hβ : 2 ≤ β) (H : ℕ → Finset (V × V)) (hinit : H 0 = ∅)
    (hsteps : ∀ i < rounds, LongPathStep G w β (H i) (H (i+1))) :
    rounds*β^2 ≤ 64*(Fintype.card V)^2 := by
  have hcount : (halfDemands G w β (H 0)).card ≤ (Fintype.card V)^2 :=
    (card_le_card (filter_subset _ _)).trans (GraphGreedy.candidates_card_le G)
  have hspent := (longPath_prefix G w β rounds hβ H hinit hsteps).2.2
  exact rounds_bound β (Fintype.card V) rounds hβ
    ((Nat.le_add_right _ _).trans (hspent.trans hcount))

/-- The first inactive state of every such trace is a legal exact hopset
within the insertion budget. -/
theorem longPath_stopping (G : V → V → Prop) (w : V → V → ℝ≥0) (β : ℕ)
    (hβ : 2 ≤ β) (H : ℕ → Finset (V × V)) (hinit : H 0 = ∅)
    (hsteps : ∀ i, LongPathActive G w β (H i) → LongPathStep G w β (H i) (H (i+1))) :
    ∃ rounds, (∀ i < rounds, LongPathActive G w β (H i)) ∧
      rounds*β^2 ≤ 64*(Fintype.card V)^2 ∧
      H rounds ⊆ candidates G ∧ (H rounds).card ≤ rounds ∧
      (∀ s t, Reachable G s t →
        hopDistance (augment G (H rounds)) (augmentWeight G w (H rounds)) s t ≤ β) ∧
      (∀ s t, distance (augment G (H rounds)) (augmentWeight G w (H rounds)) s t =
        distance G w s t) := by
  classical
  let cap := 64*(Fintype.card V)^2 / β^2
  have hstop : ∃ i, ¬ LongPathActive G w β (H i) := by
    by_contra! hactive
    have hbound := longPath_rounds_bound G w β (cap+1) hβ H hinit
      (fun i _ => hsteps i (hactive i))
    have hdiv := (Nat.le_div_iff_mul_le (by positivity : 0 < β^2)).mpr hbound
    change cap+1 ≤ cap at hdiv
    omega
  let r := Nat.find hstop
  have hr : ¬ LongPathActive G w β (H r) := Nat.find_spec hstop
  have hbefore : ∀ i < r, LongPathActive G w β (H i) := by
    intro i hi
    by_contra hn
    exact hi.not_ge (Nat.find_min' hstop hn)
  have hpref : ∀ i < r, LongPathStep G w β (H i) (H (i+1)) :=
    fun i hi => hsteps i (hbefore i hi)
  obtain ⟨hlegal,hcard,_⟩ := longPath_prefix G w β r hβ H hinit hpref
  refine ⟨r,hbefore,longPath_rounds_bound G w β r hβ H hinit hpref,hlegal,hcard,?_,?_⟩
  · intro s t hst
    by_cases heq : s = t
    · subst t
      simp
    · by_contra! hbad
      exact hr ⟨(s,t),(mem_candidates G (s,t)).mpr ⟨heq,hst⟩,hbad⟩
  · exact distance_augment G w _ hlegal

/-- One choice of an actual run, staying at the same state after stopping. -/
noncomputable def run (G : V → V → Prop) (w : V → V → ℝ≥0) (β : ℕ) (hβ : 2 ≤ β) :
    ℕ → {H : Finset (V × V) // H ⊆ candidates G}
  | 0 => ⟨∅, empty_subset _⟩
  | i+1 => by
    classical
    let H := run G w β hβ i
    exact if h : LongPathActive G w β H.1 then
      let hs := exists_legal_step H.2 hβ h
      ⟨Classical.choose hs, (Classical.choose_spec hs).1⟩ else H

private theorem run_step (G : V → V → Prop) (w : V → V → ℝ≥0) (β : ℕ) (hβ : 2 ≤ β)
    (i : ℕ) (hi : LongPathActive G w β (run G w β hβ i).1) :
    LongPathStep G w β (run G w β hβ i).1 (run G w β hβ (i+1)).1 := by
  classical
  rw [run, dite_eq_left hi]
  exact (Classical.choose_spec (exists_legal_step (run G w β hβ i).2 hβ hi)).2

/-- Select the first stopped state of the rounded path rule. For a one-hop
target use all strict closure edges with their original shortest distances. -/
noncomputable def output (G : V → V → Prop) (w : V → V → ℝ≥0) (β : ℕ) : Finset (V × V) := by
  classical
  exact if h : 2 ≤ β then
    let hs := longPath_stopping G w β h (fun i => (run G w β h i).1) rfl (run_step G w β h)
    (run G w β h (Classical.choose hs)).1
  else candidates G

theorem output_spec (G : V → V → Prop) (w : V → V → ℝ≥0) (β : ℕ) (hβ : 1 ≤ β) :
    let H := output G w β
    H ⊆ candidates G ∧ H.card*β^2 ≤ 64*(Fintype.card V)^2 ∧
      (∀ s t, Reachable G s t → hopDistance (augment G H) (augmentWeight G w H) s t ≤ β) ∧
      (∀ s t, distance (augment G H) (augmentWeight G w H) s t = distance G w s t) := by
  classical
  dsimp only
  by_cases hb : 2 ≤ β
  · rw [output, dite_eq_left hb]
    let hs := longPath_stopping G w β hb (fun i => (run G w β hb i).1) rfl (run_step G w β hb)
    obtain ⟨_, hbudget, hlegal, hcard, hhop, hdist⟩ := Classical.choose_spec hs
    exact ⟨hlegal, (Nat.mul_le_mul_right (β^2) hcard).trans hbudget, hhop, hdist⟩
  · have h1 : β = 1 := by omega
    subst β
    rw [output, dite_eq_right hb]
    refine ⟨Subset.rfl, ?_, ?_, distance_augment G w _ Subset.rfl⟩
    · simp only [one_pow, mul_one]
      exact (GraphGreedy.candidates_card_le G).trans (by omega)
    · intro s t hst
      by_cases heq : s = t
      · subst t
        simp
      · have hc : (s,t) ∈ candidates G := (mem_candidates G (s,t)).mpr ⟨heq,hst⟩
        have hs := insert_subset hc (empty_subset _)
        exact (hopDistance_augment_mono G w hs Subset.rfl hs hst).trans
          (hopDistance_insert_edge G w (empty_subset _) hc)

end GreedyShortcuts.RecapLongPath
