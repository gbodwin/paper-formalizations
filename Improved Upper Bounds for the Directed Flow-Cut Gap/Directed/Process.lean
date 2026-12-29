import Directed.Drift

noncomputable section
namespace Directed.Adaptive
open Finset Witness
variable {V : Type} [Fintype V] [LinearOrder V]
  {P : Finset (Pair V)} {U : Finset V} {w z : Weights V} {B b ρ : ℝ}
  {G : V → V → Prop} [DecidableRel G]

/-- The switch test comes before the random choice, including on an
iteration which begins a new epoch. -/
inductive Update (G : V → V → Prop) (ρ : ℝ) (P : Finset (Pair V)) (U : Finset V)
    (w : Weights V) (B : ℝ) : Weights V → ℝ → Prop where
  | stay {y} (m : Min G P U B y) (e : W P U w ≤ ρ * W P U y) : Update G ρ P U w B w B
  | adopt {y} (m : Min G P U B y) (e : ρ * W P U y < W P U w) : Update G ρ P U w B y (4*B)

def rem (U : Finset V) (w d : Weights V) (x : Step V) := U \ loss U w d x
def tail (P : Finset (Pair V)) (x : Step V) := P.erase x.1

/-- Exact finite representation of Algorithm 2, with all LP minimizers
allowed. The continuation may be different at every single tape prefix. -/
inductive Run (G : V → V → Prop) [DecidableRel G] (ρ : ℝ) :
    Finset (Pair V) → Finset V → Weights V → ℝ → Law (Finset V) → Prop where
  | done {U w B : _} : Run G ρ ∅ U w B (.pure U)
  | draw {P U w B z b : _} (pick : Update G ρ P U w B z b)
      (t : Trial P z (dist G z)) (q : ∀ _ : t.law.I, Law (Finset V))
      (rest : ∀ i, Run G ρ (tail P (t.law.out i))
        (rem U z (dist G z) (t.law.out i)) z b (q i)) :
      Run G ρ P U w B (t.law.bind q)

omit [Fintype V] [LinearOrder V] [DecidableRel G] in
theorem Update.valid (pick : Update G ρ P U w B z b) (v : OK G P U w B) (hb : 0 ≤ B) :
    OK G P U z b ∧ 0 ≤ b := by
  cases pick with
  | stay => exact ⟨v,hb⟩
  | adopt m _ => exact ⟨m.valid,by positivity⟩

theorem run_exists (ρ : ℝ) (v : OK G P U w B) (hb : 0 ≤ B) :
    ∃ p, Run G ρ P U w B p := by
  induction P using Finset.strongInductionOn generalizing U w B with
  | _ P ih =>
    by_cases hp : P = ∅
    · subst P; exact ⟨_,.done⟩
    obtain ⟨y,m⟩ := exists_min v hb
    have hs : ∃ z b, Update G ρ P U w B z b := by
      rcases le_or_gt (W P U w) (ρ * W P U y) with h | h
      · exact ⟨_,_,.stay m h⟩
      · exact ⟨_,_,.adopt m h⟩
    obtain ⟨z,b,pick⟩ := hs
    obtain ⟨vz,hz⟩ := pick.valid v hb
    obtain ⟨t⟩ := Trial.exists_trial vz (nonempty_iff_ne_empty.mpr hp)
    have e (i : t.law.I) : ∃ p, Run G ρ (tail P (t.law.out i))
        (rem U z (dist G z) (t.law.out i)) z b p :=
      ih _ (erase_ssubset (t.drawn i).1) (vz.shrink (erase_subset ..) sdiff_subset) hz
    choose q hq using e
    exact ⟨_,.draw pick t q hq⟩

theorem run_correct {p : Law (Finset V)} (h : Run G ρ P U w B p)
    (v : OK G P U w B) (hb : 0 ≤ B) :
    ∀ i, p.out i ⊆ U ∧ ∀ j ∈ P, ¬ Can G (p.out i) j.1 j.2 := by
  induction h with
  | done => exact fun _ => ⟨Subset.rfl,by simp⟩
  | @draw P U w B z b pick t q rest ih =>
    intro a
    let i := a.1
    let x := t.law.out i
    obtain ⟨vz,hz⟩ := pick.valid v hb
    have ve : OK G (tail P x) (rem U z (dist G z) x) z b :=
      vz.shrink (erase_subset ..) sdiff_subset
    obtain ⟨ha,hc⟩ := ih i ve hz a.2
    refine ⟨ha.trans sdiff_subset,?_⟩
    intro j hj
    by_cases e : j = x.1
    · subst j
      intro hcan
      have hi : x.1 ∈ P := hj
      let k : ↥P := ⟨x.1,hi⟩
      have hd := Program.metric_label (vz.nn k) (vz.far k)
      obtain ⟨r,hr,sl⟩ := level_cut hd (t.drawn i).2.1 (t.drawn i).2.2 hcan
      obtain ⟨hu,hn⟩ := mem_sdiff.mp (ha hr)
      exact hn (mem_filter.mpr ⟨hu,sl⟩)
    exact hc j (mem_erase.mpr ⟨e,hj⟩)
end Directed.Adaptive
