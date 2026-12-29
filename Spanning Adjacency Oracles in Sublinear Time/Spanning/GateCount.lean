import Spanning.Cuts
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith

namespace Spanning.Gates
open Finset
variable {V : Type} [DecidableEq V] {G H : Graph V} {S : Finset V} {o : V}

def star (o : V) (S : Finset V) := S.image (fun v => (v,o))
def attach (G : Graph V) (o : V) (S : Finset V) := G ∪ star o S
def Fresh (G : Graph V) (o : V) := ∀ e ∈ G, e.1 ≠ o ∧ e.2 ≠ o
def Separate (G : Graph V) (S : Finset V) :=
  ∀ a ∈ S, ∀ b ∈ S, Reach G a b → a = b
def Covers (G : Graph V) (o : V) (S : Finset V) :=
  ∀ x, x ≠ o → ∃ a ∈ S, Reach G x a

theorem count (S : Finset V) (fr : Fresh G o) :
    (attach G o S).card = G.card + S.card := by
  have dis : Disjoint G (star o S) := by
    apply disjoint_left.mpr
    intro e he h
    obtain ⟨v,_,rfl⟩ := mem_image.mp h
    exact (fr _ he).2 rfl
  rw [attach,card_union_of_disjoint dis,star,card_image_of_injective]
  exact fun _ _ h => congrArg Prod.fst h

theorem connected (cov : Covers G o S) (x y : V) : Reach (attach G o S) x y := by
  have path (v : V) : Reach (attach G o S) v o := by
    by_cases p : v = o
    · exact p ▸ Reach.refl _ _
    obtain ⟨a,ha,r⟩ := cov v p
    exact (r.mono (subset_union_left)).trans
      (Reach.edge (mem_union_right _ (mem_image_of_mem _ ha)))
  exact (path x).trans (path y).symm

/-- On n original vertices compare 2m/n to 2m'/(n+1) by cross
multiplication. Minimum original average one is enough. -/
theorem average {n : ℕ} {G : Graph (Fin (n+1))} {o : Fin (n+1)}
    {S : Finset (Fin (n+1))} (hn : 1 ≤ n) (fr : Fresh G o) (out : o ∉ S)
    (density : n ≤ 2*G.card) :
    let m := (attach G o S).card
    (n+1)*(2*G.card) ≤ 2*n*(2*m) ∧ n*(2*m) ≤ 3*(n+1)*(2*G.card) := by
  have c := card_le_univ (insert o S)
  rw [card_insert_of_notMem out,Fintype.card_fin] at c
  dsimp only
  rw [count S fr]
  constructor <;> nlinarith

end Spanning.Gates
