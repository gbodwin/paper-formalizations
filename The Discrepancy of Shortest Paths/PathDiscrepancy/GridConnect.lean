import PathDiscrepancy.GridFamily
import PathDiscrepancy.Connected
/-! Connectivity in the actual undirected lattice. The equal-height
and unit-rise edges suffice. Only the interlayer edges of the original
grid are traversed. No completion by nonplanar edges is needed. -/
namespace PathDiscrepancy.Ordered
variable {V : Type*} {a : V → V → Prop} {x y z : V}

theorem Reach.trans (f : Reach a x y) (g : Reach a y z) : Reach a x z := by
  obtain ⟨p,h⟩ := f
  obtain ⟨q,k⟩ := g
  exact ⟨glue p q,route_glue h k⟩

theorem Reach.turn (h : Reach a x y) (s : ∀ x y, a x y → a y x) : Reach a y x := by
  obtain ⟨p,h⟩ := h
  exact ⟨p.reverse,route_reverse s h⟩

end PathDiscrepancy.Ordered

namespace PathDiscrepancy.Grid
open Finset Ordered
variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
variable {C : Finset R} {ψ : ℕ → R} {K : Finset (Site C)} {loc : Node → Site C}
variable {S : Finset Node} {E : Finset Edge} {e : Edge}

omit [IsStrictOrderedRing R] in
theorem undirected (u v : Site C) (h : compressed E ψ K u v) : compressed E ψ K v u :=
  Or.symm h

omit [LinearOrder R] [IsStrictOrderedRing R] in
theorem placed.ends (h : placed ψ S loc) (hu : e.1 ∈ S) (hv : target e ∈ S) :
    loc e.1 = mark ψ e (loc e.1).1 ∧ loc (target e) = mark ψ e (loc (target e)).1 ∧
    (loc e.1).1.val = (e.1.1:R) ∧ (loc (target e)).1.val = (e.1.1:R)+1 := by
  have x : (loc e.1).1.val = (e.1.1:R) := congrArg (@Prod.fst R R) (h _ hu)
  have y : (loc (target e)).1.val = (e.1.1:R)+1 := by
    have z : (loc (target e)).1.val = ((e.1.1+1:ℕ):R) := congrArg (@Prod.fst R R) (h _ hv)
    simpa using z
  have left : (loc e.1).2 = e.1.2 + ψ e.1.1 := congrArg (@Prod.snd R R) (h _ hu)
  have right : (loc (target e)).2 = ((e.1.2+e.2:ℕ):R) + ψ (e.1.1+1) :=
    congrArg (@Prod.snd R R) (h _ hv)
  refine ⟨Prod.ext rfl ?_,Prod.ext rfl ?_,x,y⟩
  · simp [mark,left,x]
  · simp only [mark,y,right,grade,Nat.cast_add]
    ring

theorem link {p q : Site C} (he : e ∈ E) (hp : p ∈ K) (hq : q ∈ K)
    (mp : p = mark ψ e p.1) (mq : q = mark ψ e q.1) (span : inside e p.1 q.1) :
    Reach (compressed E ψ K) p q := by
  obtain ⟨r,hr,_,_⟩ := itinerary ψ e (· ∈ K) 0 span (mp ▸ hp) (mq ▸ hq)
  have hi := section_route he hr
  rw [← mp,← mq] at hi
  exact ⟨r,hi⟩

theorem placed.link (h : placed ψ S loc) (sub : S.image loc ⊆ K)
    (he : e ∈ E) (hu : e.1 ∈ S) (hv : target e ∈ S) :
    Reach (compressed E ψ K) (loc e.1) (loc (target e)) := by
  obtain ⟨mp,mq,x,y⟩ := h.ends hu hv
  exact Grid.link he (sub (mem_image_of_mem _ hu)) (sub (mem_image_of_mem _ hv)) mp mq
    (by simp [inside,x,y])

variable {L m D : ℕ}
theorem placed.originals (h : placed ψ (nodes L m) loc) (sub : (nodes L m).image loc ⊆ K)
    (layers : 1 < L) (unit : 1 ≤ D) (v : Node) (hv : v ∈ nodes L m) :
    Reach (compressed (lattice L m D) ψ K) (loc (0,0)) (loc v) := by
  have step : ∀ i j k : ℕ, i+1 < L → j+k < m → k ≤ D →
      Reach (compressed (lattice L m D) ψ K) (loc (i,j)) (loc (i+1,j+k)) := by
    intro i j k il jm kd
    have u : (i,j) ∈ nodes L m := mem_nodes.mpr ⟨by dsimp; omega,by dsimp; omega⟩
    have w : target ((i,j),k) ∈ nodes L m := mem_nodes.mpr ⟨il,jm⟩
    exact h.link sub (edge_iff.mpr ⟨⟨u,kd⟩,w⟩) u w
  obtain ⟨i,j⟩ := v
  have a : i < L := (mem_nodes.mp hv).1
  have b : j < m := (mem_nodes.mp hv).2
  clear hv
  have start : Reach (compressed (lattice L m D) ψ K) (loc (0,0)) (loc (0,j)) := by
    induction j with
    | zero => exact .refl _ _
    | succ j ih =>
      exact ((ih (by omega)).trans (step 0 j 1 layers b unit)).trans
        ((step 0 (j+1) 0 layers b (Nat.zero_le _)).turn undirected)
  induction i with
  | zero => exact start
  | succ i ih => exact (ih (by omega)).trans (step i j 0 a b (Nat.zero_le _))

end PathDiscrepancy.Grid
