import WeightedAdditive.Paper
import WeightedAdditive.Sequence

open Finset
open scoped Classical
noncomputable section
namespace WA
variable {V : Type} {G : Graph V} {H : Ed V} {P : Finset (V × V)} {c : ℝ}

/-- Equivalent extended distance comparison, with infinity for unreachable pairs
represented by the absence of any finite cost bound. -/
theorem spans_iff_walks :
    Spans G H P c ↔ H ⊆ G.E ∧
      ∀ p ∈ P, ∀ t, Can G G.E p.1 p.2 t → Can G H p.1 p.2 (t+c) := by
  constructor
  · rintro ⟨sub,h⟩
    exact ⟨sub,fun p hp t ht => (h p hp ⟨_,ht⟩).weaken (add_le_add_left ht.lower _)⟩
  rintro ⟨sub,h⟩
  exact ⟨sub,fun p hp r => h p hp _ (exactRoute r)⟩

def MinimumCost (G : Graph V) (H : Ed V) (x y : V) (a : ℝ) :=
  Can G H x y a ∧ ∀ t, Can G H x y t → a ≤ t

theorem definition1 :
    Spans G H P c ↔ H ⊆ G.E ∧
      ∀ p ∈ P, ∀ a, MinimumCost G G.E p.1 p.2 a →
        ∃ b, MinimumCost G H p.1 p.2 b ∧ b ≤ a+c := by
  rw [spans_iff_walks]
  constructor
  · rintro ⟨sub,h⟩
    refine ⟨sub,fun p hp a ha => ?_⟩
    have f := h p hp a ha.1
    obtain ⟨b,q,e⟩ := distance_exists ⟨_,f⟩
    exact ⟨b,⟨q,e⟩,e _ f⟩
  rintro ⟨sub,h⟩
  refine ⟨sub,fun p hp t ht => ?_⟩
  obtain ⟨a,ha⟩ := distance_exists ⟨_,ht⟩
  obtain ⟨b,hb,le⟩ := h p hp a ha
  exact hb.1.weaken (le.trans (add_le_add_left (ha.2 _ ht) _))

variable [Fintype V]
local notation "n" => Fintype.card V

theorem theorem1 (G : Graph V) (P : Finset (V × V)) :
    ∃ H, Spans G H P (2*G.W) ∧ #H^3 ≤ (9228*n)^3 * #P :=
  theorem7 G P

theorem theorem2 (G : Graph V) (P : Finset (V × V)) :
    (∃ H, Spans G H P (4*G.W) ∧ #H^7 ≤ (453003300*n)^7 * #P^2) ∧
    (∃ H, Spans G H univ (4*G.W) ∧
      #H^5 ≤ (151001100*(Nat.log 2 (n*n)+1))^5 * n^7) :=
  ⟨theorem8 G P,theorem11 G⟩

theorem theorem3 (G : Graph V) (P : Finset (V × V)) :
    (∃ H, Spans G H P (8*G.W) ∧ #H^4 ≤ (3378*n)^4 * #P) ∧
    (∃ H, Spans G H univ (8*G.W) ∧ #H^3 ≤ (18*n)^3*n) :=
  ⟨theorem9 G P,theorem12 G⟩

theorem theorem4 (G : Graph V) (S : Finset V) :
    ∃ H, Spans G H (S ×ˢ S) (4*G.W) ∧ #H^2 ≤ (14*n)^2 * #S :=
  theorem6 G S

end WA
