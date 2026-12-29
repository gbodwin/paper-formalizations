import PathDiscrepancy.Windows
import PathDiscrepancy.Graphs

/-! For two endpoints straddling the window, the entire central part of
the designated path occurs on the all-pairs geodesic, and nothing else
from the window occurs there. -/
namespace PathDiscrepancy.Window
open Finset Ordered
variable {V X R : Type*} {l : V → ℕ} {p q : List V} {x y z : V}

theorem bracket_middle (inc : p.Pairwise (fun u v => l u < l v)) (inf : q <:+: p)
    (ends : Ends q x y) (zx : l x < l z) (zy : l z < l y) : z ∈ q ↔ z ∈ p := by
  refine ⟨fun h => inf.subset h,?_⟩
  intro m
  obtain ⟨a,b,rfl⟩ := inf
  have start : x ∈ q := by
    obtain ⟨r,h⟩ := List.head?_eq_some_iff.mp ends.1
    simp [h]
  have stop : y ∈ q := by
    obtain ⟨r,h⟩ := List.getLast?_eq_some_iff.mp ends.2
    simp [h]
  obtain ⟨left,_,across⟩ := List.pairwise_append.mp inc
  rcases List.mem_append.mp m with h|h
  · rcases List.mem_append.mp h with h|h
    · exact (zx.not_ge ((List.pairwise_append.mp left).2.2 z h x start).le).elim
    exact h
  exact (zy.not_ge (across y (List.mem_append.mpr (.inr stop)) z h).le).elim

variable [Field R] [LinearOrder R] [IsStrictOrderedRing R]
variable {a : X → X → Prop} {w : X → X → R} {T : X → X → List X} {S : Finset V}
variable {f : V → X}

theorem middle (inc : p.Pairwise (fun u v => l u < l v)) (hx : x ∈ p) (hy : y ∈ p)
    (zx : l x < l z) (zy : l z < l y) (hz : z ∈ S)
    (sub : ∀ u ∈ p, u ∈ S) (inj : Set.InjOn f S)
    (g : Geodesic a w (p.map f))
    (best : ∀ u v, Geodesic a w (T u v)) (ends : ∀ u v, Ends (T u v) u v) :
    f z ∈ T (f x) (f y) ↔ z ∈ p := by
  obtain ⟨q,hq,e⟩ := bracket hx hy
  have good : Ends q x y := by
    rcases e with e|e
    · exact e
    have chain := (inc.sublist hq.sublist).isChain
    rcases ordered_ends l (fun _ _ h => h) chain e with eq|lt
    · exact ((zx.trans zy).ne (congrArg l eq.symm)).elim
    exact ((zx.trans zy).not_ge lt.le).elim
  have incl : q.map f <:+: p.map f := by
    obtain ⟨b,c,eq⟩ := hq
    exact ⟨b.map f,c.map f,by simp [← eq]⟩
  have eq := (best (f x) (f y)).eq (g.infix incl) (ends _ _).1 (ends _ _).2
    (by rw [List.head?_map,good.1]; rfl) (by rw [List.getLast?_map,good.2]; rfl)
  rw [eq,← bracket_middle inc hq good zx zy]
  constructor
  · intro m
    obtain ⟨u,hu,e⟩ := List.mem_map.mp m
    exact inj (sub _ (hq.subset hu)) hz e ▸ hu
  exact List.mem_map_of_mem

end PathDiscrepancy.Window
