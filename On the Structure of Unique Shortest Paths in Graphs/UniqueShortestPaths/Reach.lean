import UniqueShortestPaths.Boundary
import Mathlib.Tactic.Module

noncomputable section
namespace UniqueShortestPaths
open scoped Classical
open Finset
variable {V : Type*}

def Path.Uses (p : Path V) (f : Vector V) : Prop :=
  ∀ e, 0 < p.flow e → 0 < f e

def Reach (f : Vector V) (s t : V) : Prop :=
  ∃ p : Path V, p.source = s ∧ p.target = t ∧ p.Simple ∧ p.Uses f

theorem Reach.refl (f : Vector V) (v : V) : Reach f v v :=
  ⟨.last v, rfl, rfl, by simp [Path.Simple, Path.nodes], by simp [Path.Uses, Path.flow]⟩

theorem Path.source_mem (p : Path V) : p.source ∈ p.nodes := by
  cases p <;> simp [source, nodes]

theorem Path.suffix_reach {f : Vector V} {x : V} {p : Path V} (hp : p.Simple)
    (hu : p.Uses f) (hx : x ∈ p.nodes) : Reach f x p.target := by
  induction p with
  | last a =>
    simp [nodes] at hx
    subst x
    exact .refl _ _
  | step a p ih =>
    rcases List.mem_cons.mp hx with rfl | h
    · exact ⟨_, rfl, rfl, hp, hu⟩
    · refine ih (List.nodup_cons.mp hp).2 (fun e he => hu e ?_) h
      exact add_pos_of_nonneg_of_pos (edge_nonneg a p.source e) he

theorem edge_apply (a b : V) (e : Arc V) :
    edge a b e = if e.val = (a,b) then 1 else 0 := by
  by_cases h : a ≠ b
  · simp [edge, h, Pi.single_apply, Subtype.ext_iff]
  · have hn : e.val ≠ (a,b) := by
      intro he
      have := e.property
      rw [he] at this
      exact h this
    simp [edge, h, hn]

theorem Reach.prepend {f : Vector V} (e : Arc V) {t : V} (he : 0 < f e)
    (h : Reach f e.val.2 t) : Reach f e.val.1 t := by
  obtain ⟨p, hp, rfl, hsp, hu⟩ := h
  by_cases hx : e.val.1 ∈ p.nodes
  · exact Path.suffix_reach hsp hu hx
  refine ⟨.step e.val.1 p, rfl, rfl, List.nodup_cons.mpr ⟨hx,hsp⟩, ?_⟩
  intro d hd
  by_cases heq : d = e
  · exact heq.symm ▸ he
  · apply hu
    simpa [Path.flow, edge_apply, hp, ← Subtype.ext_iff, heq] using hd

variable [Fintype V]

/-- Definition 3.1 with the value supplied separately, so equal endpoints need no convention. -/
def IsFlow (s t : V) (r : ℝ) (f : Vector V) : Prop :=
  0 ≤ r ∧ 0 ≤ f ∧ incidence f = r • (unitV t - unitV s)

theorem IsFlow.reach {s t : V} {r : ℝ} {f : Vector V} (hf : IsFlow s t r f)
    (hr : 0 < r) : Reach f s t := by
  by_contra hn
  let w : V → ℝ := fun a => if Reach f a t then 1 else 0
  have hw (a : V) : unitV a ⬝ᵥ w = w a := by simp [unitV, dotProduct, Pi.single_apply]
  have ht : w t = 1 := by simp [w, Reach.refl]
  have hs : w s = 0 := by simp [w, hn]
  have hle : incidence f ⬝ᵥ w ≤ 0 := by
    change (∑ e : Arc V, f e • (unitV e.val.2 - unitV e.val.1)) ⬝ᵥ w ≤ 0
    rw [sum_dotProduct]
    refine sum_nonpos fun e _ => ?_
    rw [smul_dotProduct, sub_dotProduct, hw, hw, smul_eq_mul]
    rcases (show 0 ≤ f e from hf.2.1 e).eq_or_lt with h | h
    · rw [← h, zero_mul]
    · apply mul_nonpos_of_nonneg_of_nonpos h.le
      apply sub_nonpos.mpr
      by_cases hx : Reach f e.val.2 t
      · simp [w, hx, Reach.prepend e h hx]
      · simp [w, hx]
        split <;> simp
  rw [hf.2.2, smul_dotProduct, sub_dotProduct, hw, hw, ht, hs, smul_eq_mul, sub_zero, mul_one] at hle
  exact hr.not_ge hle

/-- A loopless simple cycle is a first arc followed by a simple return path. -/
def Path.Circuit (c : Path V) : Prop :=
  ∃ a p, c = .step a p ∧ a ≠ p.source ∧ p.target = a ∧ p.Simple

theorem circulation_cycle {f : Vector V} (hf : 0 ≤ f) (hz : incidence f = 0) (hn : f ≠ 0) :
    ∃ c : Path V, c.Circuit ∧ c.Uses f ∧ c.flow ≠ 0 := by
  obtain ⟨e,he⟩ := Function.ne_iff.mp hn
  have hp : 0 < f e := lt_of_le_of_ne (hf e) (Ne.symm he)
  let g := f - f e • edge e.val.1 e.val.2
  have hg : IsFlow e.val.2 e.val.1 (f e) g := by
    refine ⟨hp.le, fun d => ?_, ?_⟩
    · by_cases h : d = e
      · subst d
        simp [g, edge_apply]
      · simpa [g, edge_apply, ← Subtype.ext_iff, h] using (show 0 ≤ f d from hf d)
    · simp [g, hz]
      module
  obtain ⟨p, h1, h2, h3, h4⟩ := hg.reach hp
  refine ⟨.step e.val.1 p, ⟨_, _, rfl, h1.symm ▸ e.property, h2, h3⟩, ?_, ?_⟩
  · intro d hd
    by_cases h : d = e
    · subst d
      exact hp
    · have hd' : 0 < p.flow d := by
        simpa [Path.flow, edge_apply, h1, ← Subtype.ext_iff, h] using hd
      simpa [g, edge_apply, ← Subtype.ext_iff, h] using h4 d hd'
  · intro h
    have hh := congrFun h e
    simp [Path.flow, h1, edge_apply] at hh
    have hnn : 0 ≤ p.flow e := p.nonneg e
    linarith

end UniqueShortestPaths
