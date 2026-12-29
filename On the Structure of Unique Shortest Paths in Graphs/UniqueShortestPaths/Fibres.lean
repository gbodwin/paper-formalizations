import UniqueShortestPaths.Weights
import UniqueShortestPaths.Segments

/-! §3.2. A fibre is the part of a weighted system assigned to a single
commodity. Circulations can be assigned to any index. -/
noncomputable section
namespace UniqueShortestPaths
open scoped Classical
open Finset
variable {V I : Type*} {p q : Atom V}

def Fits (p q : Atom V) :=
  (q.val.source = p.val.source ∧ q.val.target = p.val.target) ∨ q.val.Circuit

theorem circuit_closed {q : Path V} (h : q.Circuit) : q.target = q.source := by
  obtain ⟨a,t,rfl,_,ht,_⟩ := h
  exact ht

theorem fits_ends (h : Fits p q) :
    q.val.ends = p.val.ends ∨ q.val.ends = 0 := by
  rcases h with ⟨hs,ht⟩|hc
  · exact .inl (by rw [Path.ends,Path.ends,hs,ht])
  · exact .inr (by simp [Path.ends,circuit_closed hc])

theorem ends_pos {p : Path V} (h : p.source ≠ p.target) :
    p.ends ⟨(p.source,p.target),h⟩ = 1 := by simp [Path.ends,edge_apply]

variable [Fintype V] {W : Weights V}

structure Fibre (p : Atom V) (W : Weights V) : Prop where
  nn : 0 ≤ W
  fits : ∀ q, 0 < W q → Fits p q
  ends : demand W = p.val.ends

theorem Fibre.inc (h : Fibre p W) : incidence (load W) = incidence p.val.flow := by
  have he : incidence (load W) = incidence (demand W) := by
    simp [load,demand,total_def,map_sum,Path.ends]
  rw [he,h.ends,Path.ends,incidence_edge,Path.incidence_flow]

theorem Fibre.point_of_only (h : Fibre p W) (hne : p.val.source ≠ p.val.target)
    (ho : ∀ q, 0 < W q → q = p) : W = point p := by
  have hz (q : Atom V) (hq : q ≠ p) : W q = 0 :=
    le_antisymm (le_of_not_gt (fun h => hq (ho q h))) (h.nn q)
  have hp : demand W = W p • p.val.ends := by
    rw [demand,total_def,sum_eq_single p]
    · intro q _ hq
      rw [hz q hq,zero_smul]
    · simp
  have he := congrFun (hp.symm.trans h.ends) (⟨(p.val.source,p.val.target),hne⟩ : Arc V)
  simp only [Pi.smul_apply,ends_pos hne,smul_eq_mul,mul_one] at he
  funext q
  by_cases hq : q = p
  · simp [point,hq,he]
  · simp [point,hq,hz q hq]

theorem Fibre.point_of_load (h : Fibre p W) (hs : p.val.Simple)
    (hne : p.val.source ≠ p.val.target) (hl : load W = p.val.flow) : W = point p := by
  apply h.point_of_only hne
  intro q hq
  have hu : q.val.Uses p.val.flow := by
    intro e he
    rw [← hl]
    exact (total_pos h.nn Path.nonneg e).mpr ⟨q,hq,he⟩
  rcases h.fits q hq with ⟨ha,hb⟩|hc
  · exact Subtype.ext (Path.eq_of_uses hs (atom_proper _) ha hb hu)
  exact False.elim (Path.no_circuit hs hc hu)

variable [Fintype I] {P : I → Atom V}

theorem Reduced.distinct_ends (hr : Reduced (tally P)) (hs : ∀ i, (P i).val.Simple)
    (i : I) : (P i).val.source ≠ (P i).val.target :=
  long_distinct (hs i) (hr.long _ (tally_pos.mpr ⟨i,rfl⟩))

omit [Fintype V] [Fintype I] in
theorem same_prescription (hc : Consistent (paths P)) {i j : I}
    (hne : (P i).val.source ≠ (P i).val.target)
    (he : (P i).val.source = (P j).val.source ∧ (P i).val.target = (P j).val.target) :
    P i = P j :=
  Subtype.ext (hc i j _ _ List.infix_rfl List.infix_rfl he.1 he.2 hne)

theorem Fibre.point_of_tally {i : I} (h : Fibre (P i) W) (hr : Reduced (tally P))
    (hs : ∀ j, (P j).val.Simple) (hc : Consistent (paths P))
    (hu : ∀ q, 0 < W q → 0 < tally P q) : W = point (P i) := by
  apply h.point_of_only (hr.distinct_ends hs i)
  intro q hq
  obtain ⟨j,rfl⟩ := tally_pos.mp (hu q hq)
  rcases h.fits _ hq with he|hp
  · exact same_prescription hc (hr.distinct_ends hs j) he
  exact False.elim (hr.distinct_ends hs j (circuit_closed hp).symm)

omit [Fintype I] in
theorem decompose_fibre {s t : V} {f : Vector V} {r : ℝ} (hd : Decomp s t r f)
    (p : Atom V) (hs : p.val.source = s) (ht : p.val.target = t) :
    ∃ W : Weights V, 0 ≤ W ∧ (∀ q, 0 < W q → Fits p q) ∧
      load W = f ∧ demand W = r • p.val.ends := by
  induction hd with
  | nil => exact ⟨0,le_rfl,by simp⟩
  | @add r b a f q ha hp _ ih =>
    obtain ⟨W,hn,hfit,hl,he⟩ := ih
    let z : Atom V := ⟨q,hp.imp (fun h => h.2.2.2) (fun h => h.2)⟩
    have hz : Fits p z := hp.imp (fun h => ⟨h.2.1.trans hs.symm,h.2.2.1.trans ht.symm⟩)
      (fun h => h.2)
    have hends : z.val.ends = b • p.val.ends := by
      change q.ends = _
      rcases hp with ⟨rfl,h1,h2,_⟩|⟨rfl,hc⟩
      · simp [Path.ends,h1,h2,hs,ht]
      · simp [Path.ends,circuit_closed hc]
    refine ⟨W + a • point z,fun x => add_nonneg (hn x) (mul_nonneg ha.le (point_nn z x)),
      fun x hx => ?_,?_,?_⟩
    · by_cases h : x = z
      · exact h.symm ▸ hz
      exact hfit x (by simpa [point,h] using hx)
    · rw [map_add,hl,map_smul,load,total_point]
    · rw [map_add,he,map_smul,demand,total_point,hends,add_smul,mul_smul]

omit [Fintype I] in
theorem fibre_exists {f : Vector V} (p : Atom V) (hf : 0 ≤ f)
    (he : incidence f = incidence p.val.flow) : ∃ W, Fibre p W ∧ load W = f := by
  have h : IsFlow p.val.source p.val.target 1 f := ⟨zero_le_one,hf,by simp [he]⟩
  obtain ⟨W,hn,hf',hl,he'⟩ := decompose_fibre (decompose h) p rfl rfl
  exact ⟨W,⟨hn,hf',by simpa using he'⟩,hl⟩

end UniqueShortestPaths
