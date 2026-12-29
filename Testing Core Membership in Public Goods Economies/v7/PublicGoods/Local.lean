import PublicGoods.Jet
set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace PublicGoods.Economy
variable {ι : Type} [Fintype ι] {a : Vec ι} {E : Economy ι} {L : Jet ι}

def room (E : Economy ι) (a : Vec ι) (i : ι) :=
  if E.u a i = 1 then 1 else 1 - E.u a i

theorem room_pos (E : Economy ι) (ha : a ∈ Box) (i : ι) : 0 < E.room a i := by
  have hu : E.u a i ≤ 1 := (E.range ha).2 i
  unfold room; split
  · exact zero_lt_one
  · rename_i hn; exact sub_pos.mpr (lt_of_le_of_ne hu hn)

def tangent (E : Economy ι) (a : Vec ι) (L : Jet ι) (x : Vec ι) (i : ι) :=
  E.u a i + sat (E.room a i) (L i (x-a))

theorem tangent_diff (E : Economy ι) (ha : a ∈ Box) (L : Jet ι) (i : ι) :
    Differentiable ℝ (fun y => E.tangent a L y i) :=
  differentiable_const _ |>.add ((sat_diff (E.room_pos ha i)).comp
    ((L i).differentiable.comp (differentiable_id.sub (differentiable_const a))))

def completion (ha : Inside a) (h : E.HasJet a L) : Economy ι where
  u := E.tangent a L
  range := by
    intro y hy
    constructor
    · intro i
      change 0 ≤ E.u a i + sat (E.room a i) (L i (y-a))
      by_cases hn : L i (y-a) ≤ 0
      · rw [sat,ite_eq_left hn]
        linarith [h.upper ha.box hy i,show 0 ≤ E.u y i from (E.range hy).1 i]
      have hp := sat_mono (E.room_pos ha.box i) (lt_of_not_ge hn)
      rw [sat_zero] at hp
      exact add_nonneg ((E.range ha.box).1 i) hp.le
    intro i
    change E.u a i + sat (E.room a i) (L i (y-a)) ≤ 1
    by_cases he : E.u a i = 1
    · simp [h.at_cap ha i he,he]
    have hs := sat_lt (E.room_pos ha.box i) (L i (y-a))
    rw [room,ite_eq_right he] at hs ⊢
    linarith
  cont := (continuous_pi fun i => (E.tangent_diff ha.box L i).continuous).continuousOn
  ext := by
    intro x y _ _ hxy i he
    have hl := h.other ha i (sub_pos.mpr hxy) (sub_eq_zero.mpr he.symm)
    rw [map_sub] at hl
    unfold tangent
    apply add_lt_add_right
    apply sat_mono (E.room_pos ha.box i)
    rw [map_sub,map_sub]
    linarith
  conc := by
    intro i
    refine ⟨convex_Icc _ _,?_⟩
    intro x _ y _ r s hr hs hrs
    have he : r • x + s • y - a = r • (x-a) + s • (y-a) := by
      rw [smul_sub,smul_sub,sub_add_sub_comm,← add_smul,hrs,one_smul]
    have hc := (sat_concave (E.room_pos ha.box i)).2
      (mem_univ (L i (x-a))) (mem_univ (L i (y-a))) hr hs hrs
    simp only [tangent,he,map_add,map_smul,smul_eq_mul] at *
    linarith [congrArg (fun z => z * E.u a i) hrs]

theorem completion_value (ha : Inside a) (h : E.HasJet a L) :
    (completion ha h).u a = E.u a := by ext; simp [completion,tangent]

theorem completion_jet (ha : Inside a) (h : E.HasJet a L) :
    (completion ha h).HasJet a L := by
  intro i
  have hf : HasFDerivAt (fun y => L i (y-a)) (L i) a := by
    simp_rw [map_sub]
    exact (L i).hasFDerivAt.sub_const _
  have hs : HasDerivAt (sat (E.room a i)) 1 (L i (a-a)) := by
    simpa using sat_deriv (E.room_pos ha.box i)
  have hh := (hs.comp_hasFDerivAt a hf).const_add (E.u a i)
  rw [one_smul] at hh
  exact hh

theorem completion_smooth (ha : Inside a) (h : E.HasJet a L) :
    (completion ha h).Smooth := E.tangent_diff ha.box L

/-- Certification by first-order data quantifies over all differentiable
economies having the same value and the same componentwise Fréchet derivative. -/
def Certified (E : Economy ι) (a : Vec ι) (L : Jet ι) :=
  E.Core a ∧ ∀ F : Economy ι, F.Smooth → F.u a = E.u a → F.HasJet a L → F.Core a

theorem completion_necessary [Nonempty ι] (ha : Inside a) (h : E.HasJet a L)
    (hc : (completion ha h).Core a) : Radial L a := by
  have hn (i : ι) : 0 ≤ L i a := by
    have hu := hc.ir.zero.2 i
    rw [completion_value] at hu
    change E.u a i + sat (E.room a i) (L i (0-a)) ≤ E.u a i at hu
    rw [zero_sub,map_neg] at hu
    by_contra! hl
    have hh := sat_mono (E.room_pos ha.box i) (neg_pos.mpr hl)
    rw [sat_zero] at hh
    linarith
  obtain ⟨r,hb,hr⟩ := ((ha.eventually a).and
    (eventually_mem_nhdsWithin (s := Ioi (0:ℝ)))).exists
  have hr' : 0 < r := hr
  have eq (i : ι) : (completion ha h).u (a + r • a) i =
      E.u a i + sat (E.room a i) (r * L i a) := by
    simp [completion,tangent]
  intro i
  apply le_antisymm _ (hn i)
  by_contra! hl
  apply interior_pareto ha.box (fun i => (ha i).2) hc.weak _ hb
  rw [completion_value]
  constructor
  · intro j
    rw [eq]
    have hh := (sat_mono (E.room_pos ha.box j)).monotone (mul_nonneg hr'.le (hn j))
    rw [sat_zero] at hh
    exact le_add_of_nonneg_right hh
  intro hle
  have hh := sat_mono (E.room_pos ha.box i) (mul_pos hr' hl)
  rw [sat_zero] at hh
  have hi := hle i
  rw [eq] at hi
  linarith

theorem local_iff [Nonempty ι] (ha : Inside a) (h : E.HasJet a L) :
    E.Certified a L ↔ Radial L a := by
  refine ⟨fun hc => completion_necessary ha h
    (hc.2 _ (completion_smooth ha h) (completion_value ha h) (completion_jet ha h)), ?_⟩
  exact fun hr => ⟨h.core ha hr,fun _ _ _ hf => hf.core ha hr⟩

/-- The external equivalence is exactly the pointwise input attributed to [15]
in Theorem 15. No claim about prices in the cited economic model is built in. -/
theorem theorem16 [Nonempty ι] (ha : Inside a) (h : E.HasJet a L)
    (Lindahl : Economy ι → Vec ι → Prop)
    (theorem15 : Lindahl E a ↔ Radial L a) :
    Lindahl E a ↔ E.Certified a L :=
  theorem15.trans (local_iff ha h).symm

open Counterexamples in
theorem radial_at_zero_insufficient :
    ∃ (F : Economy Unit) (J : Jet Unit), F.Smooth ∧ F.HasJet 0 J ∧ Radial J 0 ∧ ¬ F.Core 0 := by
  let J : Jet Unit := fun i => ContinuousLinearMap.proj i
  exact ⟨identity,J,fun i => (J i).differentiable,fun i => (J i).hasFDerivAt,
    fun i => map_zero _,identity_zero_not_core⟩

end PublicGoods.Economy
