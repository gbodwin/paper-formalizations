import Rate211
set_option autoImplicit false
open Hierarchy Modular21 Periodic61 Unequal Terminal
open scoped Classical
noncomputable section
namespace Tower
variable {l t γ r d h D : ℕ} {V X Y : Type} (F J : Alphabet l)
  (P : Unequal.Ports F J V)

namespace Steiner
open Fintype
variable {n m : ℕ} {W U : Type}

abbrev Dart (m : ℕ) := Fin m × Bool
def flip (a : Dart m) : Dart m := (a.1,!a.2)

inductive Goes (E : Dart m → W) : W → W → List (Dart m) → Prop
  | here (x : W) : Goes E x x []
  | step (a : Dart m) {y : W} {L : List (Dart m)} :
      Goes E (E (flip a)) y L → Goes E (E a) y (a::L)

variable {E : Dart m → W} {x y : W} {L : List (Dart m)}

theorem Goes.map (p : Goes E x y L) (f : W → U) :
    Goes (f ∘ E) (f x) (f y) L := by
  induction p with
  | here => exact .here _
  | step a _ ih => exact .step a ih

theorem suffixDart (w : Dart m → ℝ) (hw : ∀ a, 0≤w a)
    (p : Goes E x y L) (u : L.Nodup) {d} (e : d ∈ L) :
    ∃ R, Goes E (E d) y R ∧ R.Nodup ∧ (R.map w).sum≤(L.map w).sum := by
  induction p with
  | here => simp at e
  | step a p ih =>
    rcases List.mem_cons.mp e with rfl|f
    · exact ⟨_,.step _ p,u,le_rfl⟩
    obtain ⟨R,g,h,s⟩ := ih (List.nodup_cons.mp u).2 f
    exact ⟨_,g,h,by simp only [List.map_cons,List.sum_cons];linarith [hw a]⟩

theorem pruneDarts (w : Dart m → ℝ) (hw : ∀ a, 0≤w a) (p : Goes E x y L) :
    ∃ R, Goes E x y R ∧ R.Nodup ∧ (R.map w).sum≤(L.map w).sum := by
  induction p with
  | here => exact ⟨_,.here _,by simp,le_rfl⟩
  | step a p ih =>
    obtain ⟨R,g,h,s⟩ := ih
    by_cases f : a ∈ R
    · obtain ⟨S,b,c,j⟩ := suffixDart w hw g h f
      exact ⟨_,b,c,by simp only [List.map_cons,List.sum_cons];linarith [hw a]⟩
    exact ⟨_,.step _ g,List.nodup_cons.mpr ⟨f,h⟩,by simpa using add_le_add_right s (w a)⟩

structure Net (n m : ℕ) where
  W : Type
  port : Fin n ↪ W
  edge : Dart m → W
  weight : Fin m → ℝ
  pos : ∀ i, 0≤weight i

def price (G : Net n m) (a : Dart m) := G.weight a.1

structure Approximates (G : Graph (Fin n)) (H : Net n m) (f : ℕ → ℝ) : Prop where
  lower : ∀ x y L, Goes H.edge (H.port x) (H.port y) L →
    ∃ d, Walk G.adj x y d ∧ (d:ℝ) ≤ (L.map (price H)).sum
  upper : ∀ x y d, Shortest G x y d →
    ∃ L, Goes H.edge (H.port x) (H.port y) L ∧ (L.map (price H)).sum ≤ f d

end Steiner
end Tower
end
