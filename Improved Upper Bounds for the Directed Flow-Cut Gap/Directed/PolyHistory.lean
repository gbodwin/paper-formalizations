import Directed.PolyProb
namespace Directed.Poly
open Maker Height Finset Adaptive Fair Online
variable {V : Type} [Fintype V] [LinearOrder V] (G : V → V → Prop) [DecidableRel G]
    {P : Finset (Pair V)} {U : Finset V} {L B : ℚ} {w : Family V} {r : ℕ}
    {cmp : ℚ → ℚ → Bool} {ρ : ℝ}

def History (cmp : ℚ → ℚ → Bool) (L : ℚ) :
    ℕ → Finset (Pair V) → Finset V → Family V → ℚ → Prop
  | 0,_,_,w,_ => Short L w
  | r+1,P,U,w,B =>
    let n := Fintype.card V
    let e := prepare G cmp P U w B
    let a := weight P U w
    let b := weight P U (Maker.next G U B w)
    Short L w ∧ Short L (Maker.next G U B w) ∧
    (∀ j : ↥P, Certified (rowSet G U j.val.1 j.val.2) U B L (w j.val)) ∧
    (∀ j, (request G U B w j).1 ≤ ceiling n L) ∧
    b.num.natAbs*a.den ≤ 2^(2*mass n L) ∧ a.num.natAbs*b.den ≤ 2^(2*mass n L) ∧
    ∀ j : ↥P, ∀ Y : Finset V, History cmp L r (P.erase j.val) (U \ Y) e.1 e.2

theorem histories (test : Test cmp ρ) (v : OK G P U (real w) B) (hb : (0:ℝ) ≤ B)
    (h : Ready L r B w) (s : Short L w) :
    History G cmp L r P U w B ∧
    FitsBits (forks (Fintype.card V) L) (loop G cmp r P U w B) := by
  induction r generalizing P U w B with
  | zero => exact ⟨s,trivial⟩
  | succ r ih =>
    let e := update G cmp P U w B
    have pick : Update G ρ P U (real w) B (real e.1) e.2 := update_spec test v hb
    obtain ⟨v',b'⟩ := pick.valid v hb
    have h' := h.step G cmp P U
    have s' := short_update G h s cmp P U
    have c := compare_bound G h s P U
    constructor
    · rw [History,prepare_eq]
      refine ⟨s,proposal G h s U,?_,?_,c.1,c.2,?_⟩
      · intro j
        exact certificate (v.nn j) (v.cap j) (v.far j) hb h.bound
      · intro j
        exact graph_stop (rowSet G U j.1 j.2) U (w j) h.bound
      intro j Y
      exact (ih (v'.shrink (erase_subset _ _) sdiff_subset) b' h' s').1
    rw [loop]
    split
    next live =>
      unfold Maker.draw
      apply (local_demand L P live).chain
      intro j
      have nn : ∀ i, 0 ≤ e.1 j.val i := fun i => (Rat.cast_nonneg (K:=ℝ)).mp (v'.nn j i)
      apply (local_sampler G j.val.1 (s' j.val) nn).chain
      intro t
      exact (ih (v'.shrink (erase_subset _ _) sdiff_subset) b' h' s').2
    trivial

theorem policy_bounds (hn : 0 < Fintype.card V) (hl : 0 < L) (C : ℕ) :
    let n := Fintype.card V
    let P := initial G L
    History G (logarithmic n) L P.card P univ (fun _ _ => 1/L) (1/L) ∧
    FitsBits (forks n L) (algorithm G L C) ∧
    Fintype.card (Packet V n (power n L)) = 2^size n L := by
  have he : real (fun _ _ : _ => (1:ℚ)/L : Family V) = w0 (L:ℝ) := by
    funext j x; simp [real,lift,w0]
  have v : OK G (initial G L) univ (real (fun _ _ => (1:ℚ)/L)) (((1:ℚ)/L:ℚ):ℝ) := by
    rw [he,initial_eq G hl,Rat.cast_div,Rat.cast_one]
    exact Adaptive.start (by positivity)
  have start : Small (bits L) (1/L) := by rw [one_div]; exact (input L).inv
  obtain ⟨a,k⟩ := histories G (logarithmic_spec hn) v (by positivity) (begin_ready (initial G L) L)
    (fun _ _ => start.mono (le_max_left ..))
  exact ⟨a,(repeated_bits k _).chain (fun _ => trivial),packet_card _ _⟩
end Directed.Poly
