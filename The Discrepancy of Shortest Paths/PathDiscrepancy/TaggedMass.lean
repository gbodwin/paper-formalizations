import PathDiscrepancy.TableRMS

/-! Transfer a lower bound to the whole row space by mapping distinct
tagged pairs injectively and mapping the central columns separately. -/
namespace PathDiscrepancy.Window
open Finset
universe u v
variable {V : Type u} {I : Type v} {X J : Type*}
variable [DecidableEq V] [DecidableEq X] [DecidableEq J] [Fintype J]
variable {P : Finset I} {S : Finset V} {l : V → ℕ} {d D : ℕ}
variable {row : I → Finset V} {Y : Finset V}

theorem compare_mass (g : V × V → J) (one : Set.InjOn g (↑(S ×ˢ S) : Set (V × V)))
    (f : V → X) (inj : Set.InjOn f S) (sub : Y ⊆ S)
    (table : J → Finset X) (c : X → Bool) :
    RMS.squares (S ×ˢ S) (fun e => S.filter (fun z => f z ∈ table (g e))) Y (c ∘ f)
      ≤ RMS.squares univ table (Y.image f) c := by
  unfold RMS.squares
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg
    (subset_univ ((S ×ˢ S).image g)) (by intros; omega))
  rw [sum_image one]
  refine le_of_eq (sum_congr rfl (fun e _ => ?_))
  have eq : linearAnswer Y (S.filter (fun z => f z ∈ table (g e))) (c ∘ f) =
      linearAnswer (Y.image f) (table (g e)) c := by
    rw [linearAnswer,linearAnswer,sum_image (fun _ hx _ hy => inj (sub hx) (sub hy))]
    exact sum_congr rfl fun z hz => by simp [incidence,sub hz]
  exact congrArg (fun t : ℤ => t.natAbs^2) eq

theorem tagged {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    (ext : RMS.LarsenSpectral.{u,v,_} R) (h : LayeredInput P S row l (4*d) D)
    (k C : ℕ) (size : 4*d ≤ 2^k)
    (many : S.card * (k+1) ≤ P.card) (degree : S.card * D ≤ C*(P.card*(4*d)))
    (pp : 0 < P.card) (pd : 0 < d)
    (g : V × V → J) (one : Set.InjOn g (↑(S ×ˢ S) : Set (V × V)))
    (f : V → X) (inj : Set.InjOn f S) (U : Finset X) (inside : ∀ z ∈ S, f z ∈ U)
    (table : J → Finset X)
    (hold : ∀ i ∈ P, ∀ e ∈ tags l d row i, ∀ z ∈ band l d d S, f z ∈ table (g e) ↔ z ∈ row i) :
    ∃ Y ⊆ U, ∀ c, P.card*d^3 ≤ 4608*(16*(C+2)+2)^2 * RMS.squares univ table Y c := by
  let r := fun e => S.filter (fun z => f z ∈ table (g e))
  have cross : straddles P row l d S r := by
    intro i hi e he z hz
    unfold r
    rw [mem_filter,and_iff_right (mem_filter.mp hz).1]
    exact hold i hi e he z hz
  obtain ⟨Z,hz,low⟩ := all_mass ext h k C size many degree pp pd r cross
  refine ⟨Z.image f,image_subset_iff.mpr (fun _ m => inside _ (hz m)),fun c => ?_⟩
  exact (low (c ∘ f)).trans (Nat.mul_le_mul_left _ (compare_mass g one f inj hz table c))

end PathDiscrepancy.Window
