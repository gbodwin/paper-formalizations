import PathDiscrepancy.DPLower
import PathDiscrepancy.Raw

/-! §§9 and D. Preserve the ordered selected paths before all-pairs
completion. Only these rows are needed in the private query reduction. -/
namespace PathDiscrepancy.Ordered
open Finset Reconstruction
variable {V R : Type*} [DecidableEq V] [Fintype V] [Field R] [LinearOrder R]
def Obstruction {Ω : Type*} (R : Type*) [Field R] [LinearOrder R] (l : V → ℕ) (n B : ℕ) :=
  ∀ (E : Events Ω) (a δ s : R) (k d j : ℕ), Regime a δ s k d →
    Fintype.card V < 2^j → B * (j*k*d)^4 < n → PrivateLower E l a δ s d

end PathDiscrepancy.Ordered

namespace PathDiscrepancy.Domain
open Ordered Finset
variable {V I : Type*} [DecidableEq V] {K : Finset V}
variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
variable {P : Finset I} {n B : ℕ} {a : V → V → Prop} {w : V → V → R}
variable {Ω : Type*}

theorem obstruction (G : Finset (K × K)) (l : V → ℕ)
    (edge : ∀ u v : K, baseAdj G (fun x => l x) u v ↔ a u v)
    (pos : ∀ u v, a u v → 0 < w u v) (sym : ∀ u v, w u v = w v u)
    (varies : ∃ u v : K, l u ≠ l v)
    (p : I → List V) (selected : ∀ i ∈ P, ∃ s t, uniqueSimple a w s t (p i) ∧
      (p i).toFinset ⊆ K ∧ (p i).IsChain (fun x y => l x < l y))
    (hard : lowerWitness P K (fun i => (p i).toFinset) n B) :
    Obstruction (Ω := Ω) R (fun x : K => l x) n B := by
  classical
  have ex : ∀ i ∈ P, ∃ q : List K, q.map Subtype.val = p i := by
    intro i hi
    obtain ⟨_,_,_,sub,_⟩ := selected _ hi
    exact represent _ sub
  choose! q hq using ex
  intro E mul δ s k d j params size loss
  refine privacy_transfer E params (G := G) (w := fun x y : K => w x y)
    (fun x y h => pos _ _ ((edge _ _).mp h)) (fun _ _ => sym _ _) varies
    q ?_ (restriction p q hq hard) size loss
  intro i hi
  obtain ⟨_,_,h,_,inc⟩ := selected _ hi
  obtain ⟨s,t,g⟩ := included edge h (hq _ hi)
  rw [← hq i hi] at inc
  exact ⟨chain_along g.1.2.2 ((List.isChain_map (R := fun x y => l x < l y) Subtype.val).mp inc),s,t,g⟩

end PathDiscrepancy.Domain
