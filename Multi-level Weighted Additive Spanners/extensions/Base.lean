import MLWAS
namespace MLWAS.Continuous.Original
open Finset
open scoped Classical
noncomputable section
variable {V : Type} {G : Graph V} {S : ℕ → Finset V} {L : ℕ} {R : ℕ → Edges V}

def system (G : Graph V) (S : ℕ → Finset V) (nested : Antitone S)
    (B : V → V → ℝ) (pos : ∀ x y, 0 ≤ B x y) : Problem (Sym2 V) where
  edges := G.E
  test i H := ∀ x ∈ S i, ∀ y ∈ S i, Covers G H (B x y) x y
  full _ x _ y _ _ p := ⟨_,p,le_add_of_nonneg_right (pos x y)⟩
  relax h sub q x hx y hy d p := by
    obtain ⟨_,r,l⟩ := q x (nested h hx) y (nested h hy) _ p
    exact ⟨_,r.mono sub,l⟩

theorem standard (nested : Antitone S) :
    system G S nested (fun _ _ => 2*G.W) (fun _ _ => by have := G.pos; positivity) =
      network G S nested := rfl

end
end MLWAS.Continuous.Original
