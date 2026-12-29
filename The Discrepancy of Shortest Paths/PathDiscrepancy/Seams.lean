import PathDiscrepancy.Slabs
import PathDiscrepancy.Board

/-! Split each vertical line into two consecutive integer abscissas.
An internal edge traverses their gap. A connector follows its original
line in each old strip and stays horizontal over intermediate gaps.
The bends are part of the drawing, never extra graph vertices. -/
namespace PathDiscrepancy.Grid
open Finset Ordered
variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
variable {C : Finset R} {K : Finset (Site C)} {E : Finset Edge} {ψ : ℕ → R}

def wall (u : K × Bool) : ℕ := 2*index K u.1 + u.2.toNat
def ordinate (u : K × Bool) : R := u.1.val.2

inductive Seam (E : Finset Edge) (ψ : ℕ → R) (K : Finset (Site C)) :
    K × Bool → K × Bool → Prop where
  | horizontal (u : K) : Seam E ψ K (u,false) (u,true)
  | crossing (u v : K) (e : (u,v) ∈ links E ψ K) : Seam E ψ K (u,true) (v,false)

noncomputable def track (u v : K × Bool) (j : ℕ) : R :=
  if u.2 then u.1.val.2 + (coord C (j/2) - u.1.val.1.val) * rise u.1.val v.1.val
  else u.1.val.2

omit [IsStrictOrderedRing R] in
theorem seam_iff (u v : K × Bool) :
    graph (links E ψ K) (index K) u v ↔ Seam E ψ K u v ∨ Seam E ψ K v u := by
  constructor
  · obtain ⟨u,b⟩ := u
    obtain ⟨v,c⟩ := v
    cases b <;> cases c <;> simp [graph,adj]
    · intro h
      by_cases e : u = v
      · subst v
        exact .inl (.horizontal _)
      exact .inr (.crossing _ _ (connector e h).1)
    · intro h
      by_cases e : v = u
      · subst v
        exact .inr (.horizontal _)
      exact .inl (.crossing _ _ (connector e h).1)
  have f : ∀ x y, Seam E ψ K x y → graph (links E ψ K) (index K) x y := by
    intro x y h
    cases h with
    | horizontal u => exact internal_adj _ _ u
    | crossing u v e => exact forward ⟨e,link_level e⟩
  exact fun h => h.elim (f _ _) (fun k => (Ordered.symm _ _ _).mpr (f _ _ k))

omit [IsStrictOrderedRing R] in
theorem wall_site (u : K × Bool) : coord C (wall u / 2) = u.1.val.1.val := by
  have eq : wall u / 2 = index K u.1 := by
    unfold wall
    cases u.2 <;> simp
    omega
  rw [eq]
  exact coord_rank u.1.val.1.property

omit [IsStrictOrderedRing R] in
theorem wall_inj (u v : K × Bool) (a : wall u = wall v) (b : ordinate u = ordinate v) :
    u = v := by
  have e := wall_site u
  rw [a,wall_site] at e
  have fst : u.1 = v.1 := Subtype.ext (Prod.ext (Subtype.ext e.symm) b)
  refine Prod.ext fst ?_
  unfold wall at a
  rw [fst] at a
  cases hu : u.2 <;> cases hv : v.2 <;> simp_all

theorem track_ends (u v : K × Bool) (h : Seam E ψ K u v) :
    wall u < wall v ∧ track u v (wall u) = ordinate u ∧ track u v (wall v) = ordinate v := by
  cases h with
  | horizontal u => simp [wall,track,ordinate]
  | crossing u v e =>
    have lt := link_level e
    have ne := (sub_pos.mpr (level_lt (u := u.val) (v := v.val) lt)).ne'
    refine ⟨by simp [wall]; omega,?_,?_⟩
    · simp [track,wall_site,ordinate]
    · simp only [track,↓reduceIte,wall_site,ordinate,rise]
      rw [mul_div_cancel₀ _ ne]
      ring

variable {j : ℕ} {t : R}

omit [IsStrictOrderedRing R] in
theorem horizontal_point (u : K) (h : openArc (wall (u,false)) (wall (u,true)) j t) :
    j = 2*index K u ∧ (project C j t,sample (track (u,false) (u,true)) j t) = xy u.val := by
  simp only [wall,Bool.toNat_false,Bool.toNat_true,add_zero,openArc] at h
  have e : j = 2*index K u := by omega
  have a : j/2 = index K u := by omega
  have b : (j+1)/2 = index K u := by omega
  have k : coord C (index K u) = u.val.1.val := coord_rank u.val.1.property
  refine ⟨e,Prod.ext ?_ ?_⟩
  · simp only [project,a,b,k,xy,mix]; ring
  simp [sample,track,xy,mix]; ring

theorem connector_point (u v : K)
    (h : openArc (wall (u,true)) (wall (v,false)) j t) :
    interior u.val v.val (project C j t,sample (track (u,true) (v,false)) j t) := by
  have lt := between (u := u.val) (v := v.val) h
  refine ⟨lt.1,lt.2,?_⟩
  simp only [project,sample,track,↓reduceIte,mix]
  ring

end PathDiscrepancy.Grid
