import PathDiscrepancy.TagMass
import PathDiscrepancy.Middle

/-! Convert the pair count into a bound on the actual table via an
injective placement of the original vertex set. -/
namespace PathDiscrepancy.Window
open Finset Ordered
universe u v
variable {V : Type u} {I : Type v} {X : Type*} [DecidableEq V] [DecidableEq X]
variable {P : Finset I} {S : Finset V} {l : V → ℕ} {d D : ℕ}
variable {f : V → X} {Y : Finset V}

theorem copies [Fintype X] (inj : Set.InjOn f S) (sub : Y ⊆ S)
    (T : X → X → List X) (c : X → Bool) :
    RMS.squares (S ×ˢ S) (fun e => S.filter (fun z => f z ∈ T (f e.1) (f e.2))) Y (c ∘ f)
      ≤ RMS.squares (univ : Finset (X × X)) (fun e => (T e.1 e.2).toFinset) (Y.image f) c := by
  let g := fun e : V × V => (f e.1,f e.2)
  have one : Set.InjOn g (↑(S ×ˢ S) : Set (V × V)) := by
    intro e he j hj eq
    have a := mem_product.mp he
    have b := mem_product.mp hj
    exact Prod.ext (inj a.1 b.1 (congrArg Prod.fst eq)) (inj a.2 b.2 (congrArg Prod.snd eq))
  unfold RMS.squares
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg
    (subset_univ ((S ×ˢ S).image g)) (by intros; omega))
  rw [sum_image one]
  refine le_of_eq (sum_congr rfl (fun e _ => ?_))
  have eq : linearAnswer Y (S.filter (fun z => f z ∈ T (f e.1) (f e.2))) (c ∘ f) =
      linearAnswer (Y.image f) (T (g e).1 (g e).2).toFinset c := by
    rw [linearAnswer,linearAnswer,sum_image (fun _ hx _ hy => inj (sub hx) (sub hy))]
    exact sum_congr rfl fun z hz => by simp [incidence,g,sub hz]
  exact congrArg (fun t : ℤ => t.natAbs^2) eq

theorem system {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    [Fintype X] (ext : RMS.LarsenSpectral.{u,v,_} R)
    {paths : I → List V} (h : LayeredInput P S (fun i => (paths i).toFinset) l (4*d) D)
    (k C : ℕ) (size : 4*d ≤ 2^k)
    (many : S.card * (k+1) ≤ P.card) (degree : S.card * D ≤ C*(P.card*(4*d)))
    (pp : 0 < P.card) (pd : 0 < d)
    (inc : ∀ i ∈ P, (paths i).Pairwise (fun x y => l x < l y))
    (inj : Set.InjOn f S) {a : X → X → Prop} {w : X → X → R}
    (geo : ∀ i ∈ P, Geodesic a w ((paths i).map f))
    (T : X → X → List X) (best : ∀ x y, Geodesic a w (T x y))
    (ends : ∀ x y, Ends (T x y) x y) :
    ∃ Y : Finset X, ∀ c, P.card*d^3 ≤ 4608*(16*(C+2)+2)^2 *
      RMS.squares (univ : Finset (X × X)) (fun e => (T e.1 e.2).toFinset) Y c := by
  let table := fun e : V × V => S.filter (fun z => f z ∈ T (f e.1) (f e.2))
  have cross : straddles P (fun i => (paths i).toFinset) l d S table := by
    intro i hi e m z hz
    obtain ⟨x,y⟩ := e
    obtain ⟨mx,_,lx⟩ := mem_filter.mp (mem_product.mp m).1
    obtain ⟨my,ly,_⟩ := mem_filter.mp (mem_product.mp m).2
    change l x < 0+d at lx
    change 3*d ≤ l y at ly
    obtain ⟨sz,low,up⟩ := mem_filter.mp hz
    unfold table
    rw [mem_filter,and_iff_right sz,List.mem_toFinset]
    exact middle (inc i hi) (x := x) (y := y) (List.mem_toFinset.mp mx) (List.mem_toFinset.mp my)
      (by omega) (by omega) sz (fun _ m => h.inside i hi (List.mem_toFinset.mpr m)) inj (geo i hi) best ends
  obtain ⟨Z,hz,low⟩ := all_mass ext h k C size many degree pp pd table cross
  exact ⟨Z.image f,fun c => (low (c ∘ f)).trans (Nat.mul_le_mul_left _ (copies inj hz T c))⟩

end PathDiscrepancy.Window
