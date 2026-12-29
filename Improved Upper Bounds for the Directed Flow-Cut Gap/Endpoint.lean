import Directed.Original
import Directed.FairLevels
namespace Directed.Endpoint
open Adaptive Finset Witness Fair
variable {V : Type} {G : V → V → Prop} {w d r : V → ℝ} {a b : V} {S : Finset V} {t : ℝ}

theorem lemma11 (edge : ∀ x y, G x y → r y ≤ r x + w x)
    (c : Can G S a b) (ha : r a ≤ t) (hb : t < r b) :
    (r a ≤ t ∧ t ≤ r a+w a) ∨ ∃ x ∈ S, r x ≤ t ∧ t ≤ r x+w x := by
  rcases separate edge c ha hb with ⟨h,k⟩|⟨x,m,h,k⟩
  · exact .inl ⟨h,k.le⟩
  exact .inr ⟨x,m,h,k.le⟩

theorem touch (edge : ∀ x y, G x y → d y ≤ d x + w x)
    (c : Can G S a b) (ha : d a < t) (hb : t ≤ d b) :
    (d a < t ∧ t ≤ d a+w a) ∨ ∃ x ∈ S, d x < t ∧ t ≤ d x+w x := by
  induction c with
  | refl => exact (ha.not_ge hb).elim
  | edge e => exact .inl ⟨ha,hb.trans (edge _ _ e)⟩
  | @step u v z e hv _ ih =>
    rcases lt_or_ge (d v) t with h | h
    · exact .inr ((ih h hb).elim (fun sl => ⟨v,hv,sl⟩) id)
    exact .inl ⟨ha,h.trans (edge _ _ e)⟩

theorem closed_cut (h : Label G w d a b) (clip : ∀ x, d x = min 1 (r x))
    (lo : 0 ≤ t) (hi : t ≤ 1) (c : Can G S a b) :
    ∃ x ∈ S, r x ≤ t ∧ t ≤ r x+w x := by
  have get (x) (p : d x < 1) : d x = r x :=
    (clip x).trans (min_eq_right (le_of_not_gt fun e =>
      p.not_ge (by rw [clip,min_eq_left e.le])))
  rcases lt_or_eq_of_le hi with ht|rfl
  · obtain ⟨x,m,l,u⟩ := level_cut h lo ht c
    rw [get x (l.trans_lt ht)] at u l
    exact ⟨x,m,l,u.le⟩
  have p : ∃ x ∈ S, d x < 1 ∧ 1 ≤ d x+w x := by
    cases c with
    | refl => exact (h.ne rfl).elim
    | edge e => exact (zero_lt_one.not_ge (h.last.trans (h.first _ e))).elim
    | step e hx tail =>
      exact (touch h.edge tail ((h.first _ e).trans_lt zero_lt_one) h.last).elim
        (fun a => ⟨_,hx,a⟩) id
  obtain ⟨x,m,l,u⟩ := p
  rw [get x l] at u l
  exact ⟨x,m,l.le,u⟩

variable [Fintype V] [LinearOrder V] [DecidableRel G]
  {P : Finset (Pair V)} {U Z : Finset V} {z : Weights V} {B ρ L : ℝ}

/-- Literal algorithm on arbitrary levels in [0,1] with any representation
of distances above one. No probability or computability restriction. -/
inductive Play (G : V → V → Prop) [Fintype V] [LinearOrder V] [DecidableRel G]
    (ρ : ℝ) : Finset (Pair V) → Finset V → Weights V → ℝ → Finset V → Prop where
  | done {U z B : _} : Play G ρ ∅ U z B U
  | draw {P U z B y b Z t j r : _} (u : Update G ρ P U z B y b) (m : j ∈ P)
      (lo : 0 ≤ t) (hi : t ≤ 1) (clip : ∀ x, dist G y j x = min 1 (r x))
      (next : Play G ρ (P.erase j) (U \ closed U (y j) r t) y b Z) :
      Play G ρ P U z B Z

theorem final_cut (p : Play G ρ P U z B Z) (v : OK G P U z B) (hb : 0 ≤ B) :
    Z ⊆ U ∧ ∀ j ∈ P, ¬ Can G Z j.1 j.2 := by
  induction p with
  | done => exact ⟨Subset.rfl,by simp⟩
  | @draw P U z B y b Z t j r u m lo hi clip _ ih =>
    obtain ⟨vy,hy⟩ := u.valid v hb
    obtain ⟨sub,hit⟩ := ih (vy.shrink (erase_subset ..) sdiff_subset) hy
    refine ⟨sub.trans sdiff_subset,fun i k => ?_⟩
    by_cases e : i=j
    · subst i
      intro c
      let a : ↥P := ⟨j,m⟩
      have lab := Program.metric_label (vy.nn a) (vy.far a)
      obtain ⟨x,mx,hx⟩ := closed_cut lab clip lo hi c
      obtain ⟨xU,no⟩ := mem_sdiff.mp (sub mx)
      exact no (mem_filter.mpr ⟨xU,hx⟩)
    exact hit i (mem_erase.mpr ⟨e,k⟩)

theorem lemma12 (hl : 0 < L)
    (p : Play G ρ (P0 G L) univ (w0 L) (1/L) Z) :
    Program.Transversal G L (univ \ Z) := by
  intro a b hab l hlst
  have he : (a,b) ∈ P0 G L := by
    refine mem_filter.mpr ⟨mem_univ _,(Program.metric_far (fun _ => (by positivity : 0 ≤ 1/L))).mpr
      ((far_simple (fun _ => by positivity)).mpr ?_)⟩
    intro t h
    simp only [sum_const,nsmul_eq_mul,List.toFinset_card_of_nodup h.2.1,mul_one_div]
    exact (one_le_div hl).mpr (hab _ h)
  by_contra! e
  apply (final_cut p (Adaptive.start hl) (by positivity)).2 _ he
  exact hlst.1.can fun x hx => by simpa using e x hx

theorem playable (v : OK G P U z B) (hb : 0 ≤ B)
    (levels : Finset (Pair V) → ℝ) (good : ∀ D, 0 ≤ levels D ∧ levels D ≤ 1) :
    ∃ Z, Play G ρ P U z B Z := by
  induction P using Finset.strongInductionOn generalizing U z B with
  | _ P ih =>
    by_cases h : P = ∅
    · subst P; exact ⟨_,.done⟩
    obtain ⟨j,hj⟩ := nonempty_iff_ne_empty.mpr h
    obtain ⟨y,m⟩ := exists_min v hb
    have step : ∃ w b, Update G ρ P U z B w b := by
      rcases le_or_gt (W P U z) (ρ*W P U y) with e|e
      · exact ⟨_,_,.stay m e⟩
      exact ⟨_,_,.adopt m e⟩
    obtain ⟨w,b,f⟩ := step
    obtain ⟨vw,bw⟩ := f.valid v hb
    let r := dist G w j
    let X := closed U (w j) r (levels P)
    obtain ⟨Y,q⟩ := ih (P.erase j) (erase_ssubset hj) (U:=U \ X)
      (vw.shrink (erase_subset ..) sdiff_subset) bw
    have lab := Program.metric_label (vw.nn ⟨j,hj⟩) (vw.far ⟨j,hj⟩)
    exact ⟨Y,.draw f hj (good P).1 (good P).2 (r:=r) (fun x => (min_eq_right (lab.hi x)).symm) q⟩
end Directed.Endpoint
