import LightEFTSpanners.CorrectedPackingDegree

/-! A parallel-edge network contributes both orientations of every
edge. Exactly one arc per crossing identity leaves a cut. -/
namespace LightEFTSpanners.Pack
open Finset HalfSupport Flow
variable {U E : Type*} [DecidableEq U] {n : ℕ}

def Robust (G : Net U E) (D : Finset E) (k : ℕ) (a b : U) :=
  ∀ S, Cross S a b → k ≤ (boundary G D S).card

theorem robust_one (G : Net U E) (D : Finset E) (e : E) :
    Robust G D 1 (G e).1 (G e).2 ↔ Spans G D e := by
  unfold Robust Spans
  constructor
  · intro h S hs
    obtain ⟨f,hf⟩ := card_pos.mp (h S hs)
    exact ⟨f,mem_filter.mp hf⟩
  · intro h S hs
    obtain ⟨f,hf,hc⟩ := h S hs
    exact card_pos.mpr ⟨f,mem_filter.mpr ⟨hf,hc⟩⟩

theorem boundary_compl [Fintype U] (G : Net U E) (D : Finset E) (S : Finset U) :
    boundary G D Sᶜ = boundary G D S := by
  ext e
  unfold boundary
  rw [mem_filter,mem_filter]
  simp only [Across,Cross,mem_compl]
  tauto

def arc (x y u v : Fin n) : ℕ := if u = x then (if v = y then 1 else 0) else 0

def multi (G : Net (Fin n) E) (D : Finset E) : Capacity n :=
  tabulate fun u v => ∑ e ∈ D, (arc (G e).1 (G e).2 u v + arc (G e).2 (G e).1 u v)

theorem arc_sum (x y : Fin n) (S : Finset (Fin n)) :
    ∑ u ∈ S, ∑ v ∈ Sᶜ, arc x y u v = if x ∈ S ∧ y ∉ S then 1 else 0 := by
  rw [sum_comm]
  by_cases hx : x ∈ S <;> by_cases hy : y ∈ S <;> simp [arc,hx,hy]

theorem multi_cut (G : Net (Fin n) E) (D : Finset E) (S : Finset (Fin n)) :
    cutValue (multi G D) S = (boundary G D S).card := by
  simp only [cutValue,multi,at_cell,boundary_sum]
  conv_lhs =>
    arg 2
    ext u
    rw [sum_comm]
  rw [sum_comm]
  refine sum_congr rfl fun e _ => ?_
  simp only [sum_add_distrib,arc_sum]
  by_cases ha : (G e).1 ∈ S <;> by_cases hb : (G e).2 ∈ S <;>
    simp [Across,Cross,ha,hb]

def joined (G : Net (Fin n) E) (D : Finset E) (k : ℕ) (a b : Fin n) :=
  reaches (multi G D) a b k

theorem joined_spec (G : Net (Fin n) E) (D : Finset E) (k : ℕ) (a b : Fin n) :
    joined G D k a b = true ↔ Robust G D k a b := by
  rw [joined,reaches_iff]
  simp only [Lower,multi_cut]
  constructor
  · intro h S hs
    rcases hs with ⟨ha,hb⟩ | ⟨hb,ha⟩
    · exact h S ha hb
    · simpa only [boundary_compl] using h Sᶜ (mem_compl.mpr ha) (by simpa using hb)
  · exact fun h S ha hb => h S (Or.inl ⟨ha,hb⟩)

def canSpan (G : Net (Fin n) E) : Test E :=
  fun D e => joined G D 1 (G e).1 (G e).2

theorem canSpan_spec (G : Net (Fin n) E) : Tests G (canSpan G) := by
  intro D e
  exact (joined_spec _ _ _ _ _).trans (robust_one _ _ _)

end LightEFTSpanners.Pack
