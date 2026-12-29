import UniqueShortestPaths.Reach
import Mathlib.Data.Finset.Max

/-! Fact 3.8. Peel positive multiples of simple paths or simple cycles.
An extra coordinate tracks the residual demand, including a possible singleton path.
-/
noncomputable section
namespace UniqueShortestPaths
open scoped Classical
open Finset
variable {V : Type*}

def Piece (s t : V) (b : ℝ) (p : Path V) : Prop :=
  (b = 1 ∧ p.source = s ∧ p.target = t ∧ p.Simple) ∨ (b = 0 ∧ p.Circuit)

/-- The constructors are a finite list of positive summands. -/
inductive Decomp (s t : V) : ℝ → Vector V → Prop
  | nil : Decomp s t 0 0
  | add {r b a : ℝ} {f : Vector V} {p : Path V} (ha : 0 < a)
      (hp : Piece s t b p) (rest : Decomp s t r f) :
      Decomp s t (r + a * b) (f + a • p.flow)

def mass {E : Type*} (r : ℝ) (f : E → ℝ) : Option E → ℝ
  | none => r
  | some e => f e

def active {E : Type*} [Fintype E] (f : E → ℝ) := univ.filter fun i => 0 < f i

theorem peel {E : Type*} [Fintype E] {f d : E → ℝ}
    (hf : 0 ≤ f) (hd : 0 ≤ d) (hn : ∃ i, 0 < d i)
    (hu : ∀ i, 0 < d i → 0 < f i) :
    ∃ a : ℝ, 0 < a ∧ 0 ≤ f - a • d ∧ (active (f - a • d)).card < (active f).card := by
  obtain ⟨j,hj⟩ := hn
  obtain ⟨i,hi,hmin⟩ := exists_min_image (active d) (fun k => f k / d k)
    ⟨j, mem_filter.mpr ⟨mem_univ _,hj⟩⟩
  have hi' := (mem_filter.mp hi).2
  let a := f i / d i
  have ha : 0 < a := div_pos (hu _ hi') hi'
  refine ⟨a, ha, fun k => sub_nonneg.mpr ?_, card_lt_card ⟨?_, ?_⟩⟩
  · change a * d k ≤ f k
    rcases (show 0 ≤ d k from hd k).eq_or_lt with hk|hk
    · rw [← hk, mul_zero]
      exact hf k
    exact (le_div_iff₀ hk).mp (hmin k (mem_filter.mpr ⟨mem_univ _,hk⟩))
  · intro k hk
    have h : 0 < f k - a * d k := (mem_filter.mp hk).2
    exact mem_filter.mpr ⟨mem_univ _, (show 0 ≤ a * d k from
      mul_nonneg ha.le (hd k)).trans_lt (sub_pos.mp h)⟩
  · intro h
    have hlt : 0 < f i - a * d i := (mem_filter.mp (h (mem_filter.mpr
      ⟨mem_univ i, hu _ hi'⟩))).2
    rw [show a * d i = f i from div_mul_cancel₀ _ hi'.ne', sub_self] at hlt
    exact lt_irrefl _ hlt

variable [Fintype V]

theorem Piece.balance {s t : V} {p : Path V} {b : ℝ} (h : Piece s t b p) :
    incidence p.flow = b • (unitV t - unitV s) := by
  rcases h with ⟨rfl,h1,h2,_⟩ | ⟨rfl,a,q,rfl,_,ht,_⟩
  · simp [h1,h2]
  · rw [Path.incidence_flow]
    simp [Path.source, Path.target, ht]

theorem IsFlow.piece {s t : V} {r : ℝ} {f : Vector V} (hf : IsFlow s t r f)
    (h : r ≠ 0 ∨ f ≠ 0) :
    ∃ (b : ℝ) (p : Path V), Piece s t b p ∧ 0 ≤ b ∧
      (∃ i, 0 < mass b p.flow i) ∧ (∀ i, 0 < mass b p.flow i → 0 < mass r f i) := by
  rcases hf.1.eq_or_lt with hr|hr
  · subst r
    obtain ⟨c,hc,hu,hn⟩ := circulation_cycle hf.2.1 (by simpa using hf.2.2)
      (h.resolve_left (not_not.mpr rfl))
    obtain ⟨e,he⟩ := Function.ne_iff.mp hn
    refine ⟨0,c,.inr ⟨rfl,hc⟩,le_rfl,⟨some e,lt_of_le_of_ne (c.nonneg e) (Ne.symm he)⟩,?_⟩
    rintro (_|d)
    · exact id
    · exact hu d
  · obtain ⟨p,h1,h2,h3,hu⟩ := hf.reach hr
    refine ⟨1,p,.inl ⟨rfl,h1,h2,h3⟩,zero_le_one,⟨none,zero_lt_one⟩,?_⟩
    rintro (_|d)
    · exact fun _ => hr
    · exact hu d

theorem decompose {s t : V} {r : ℝ} {f : Vector V} (hf : IsFlow s t r f) :
    Decomp s t r f := by
  by_cases h : r = 0 ∧ f = 0
  · obtain ⟨rfl,rfl⟩ := h
    exact .nil
  obtain ⟨b,p,hp,hb,hn,hu⟩ := hf.piece (not_and_or.mp h)
  have hf' : 0 ≤ mass r f := by
    rintro (_|e)
    · exact hf.1
    · exact hf.2.1 e
  have hd : 0 ≤ mass b p.flow := by
    rintro (_|e)
    · exact hb
    · exact p.nonneg e
  obtain ⟨a,ha,hg,hlt⟩ := peel hf' hd hn hu
  have hm : mass r f - a • mass b p.flow = mass (r - a * b) (f - a • p.flow) := by
    funext i
    cases i <;> rfl
  have hrest : IsFlow s t (r - a * b) (f - a • p.flow) := by
    refine ⟨hg none, fun e => hg (some e), ?_⟩
    rw [map_sub, map_smul, hf.2.2, hp.balance, sub_smul, mul_smul]
  have hh := Decomp.add ha hp (decompose hrest)
  simpa only [sub_add_cancel] using hh
termination_by (active (mass r f)).card
decreasing_by simpa only [hm] using hlt

omit [Fintype V] in
theorem Decomp.boundary_sum {s t : V} {r : ℝ} {f : Vector V} (h : Decomp s t r f) :
    ∃ l : List (ℝ × Path V), (∀ x ∈ l, 0 < x.1 ∧ (x.2.Simple ∨ x.2.Circuit)) ∧
      (l.map (fun x => x.1 • x.2.boundary)).sum = f - r • edge s t := by
  induction h with
  | nil => exact ⟨[], by simp⟩
  | @add r b a f p ha hp _ ih =>
    obtain ⟨l,hl,he⟩ := ih
    refine ⟨(a,p) :: l, ?_, ?_⟩
    · intro x hx
      rcases List.mem_cons.mp hx with rfl|hx
      · exact ⟨ha, hp.imp (fun h => h.2.2.2) (fun h => h.2)⟩
      exact hl _ hx
    · simp only [List.map_cons,List.sum_cons,he]
      unfold Path.boundary
      rcases hp with ⟨rfl,h1,h2,_⟩ | ⟨rfl,x,q,rfl,_,ht,_⟩
      · rw [h1,h2]
        module
      · simp only [Path.source, Path.target, ht, edge_diag]
        module

end UniqueShortestPaths
