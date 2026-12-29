import DegreeBudget
import AlignChance
namespace DynamicSpanners.Density
open Regroup Regroup.Link Restore Finset
variable {V : Type*} [LinearOrder V] [Fintype V]

/-- The initial overflow count on construction is M, and on promotion is N.
A bank lives for its construction epoch and one active epoch. -/
structure Layout (G : Graph V) (k : ℕ) where
  w : Bank V
  M : ℕ
  N : ℕ
  ok : w.ok
  eq : w.graph = extra k G
  first : near M N
  second : near N w.graph.card

def Layout.width {G : Graph V} {k : ℕ} (a : Layout G k) := span (Fintype.card V) k a.M
def Layout.book {G : Graph V} {k : ℕ} (a : Layout G k) := views G a.w a.width

theorem size_ok {G : Graph V} {k : ℕ} (n2 : 2 ≤ Fintype.card V) (a : Layout G k) :
    a.book.card ≤ 10*Fintype.card V :=
  panel_cost n2 a.first a.second a.ok

theorem local_cost {G : Graph V} {k D : ℕ} (n2 : 2 ≤ Fintype.card V) (a : Layout G k)
    (h : Degree G D) (m : (extra k G).Nonempty) : a.width ≤ 5*D := by
  have e := active h m
  exact price n2 a.first a.second (a.eq.symm ▸ e.2) e.1

theorem at_time {G : Graph V} {k : ℕ} (n9 : 9 ≤ Fintype.card V) (a : Layout G k)
    (h : Single G) (x : ℕ) :
    Reliable V x (Fintype.card V*(Fintype.card V+1))
      (fun xs => Both G a.w k a.width (seed x xs k)) := by
  have n2 : 2 ≤ Fintype.card V := by omega
  have dk := (range_bound (k:=k) n2 a.first a.second).1
  have b : a.book.card ≤ Fintype.card V*(Fintype.card V+1) :=
    (size_ok n2 a).trans (by rw [Nat.mul_comm 10];exact Nat.mul_le_mul_left _ (by omega))
  have r := (reliable_book a.book x k).weaken
    (Q:=fun xs => Both G a.w k a.width (seed x xs k))
    (fun _ t => both a.ok a.eq dk h t)
  exact r.trans (Nat.mul_le_mul_right _ b)

/-- The layout sequence is fixed before drawing the single random tape. -/
theorem simultaneous {k p : ℕ} {E : ℕ → V × V} (h : ∀ i, Single (graph E i))
    (a : ∀ i, Layout (graph E i) k) (n9 : 9 ≤ Fintype.card V)
    (I : Finset ℕ) (l : I.card ≤ 4*(Fintype.card V)^2) :
    let n := Fintype.card V
    let x := rounds p n
    let U := tapes V (x*(n+1))
    (∀ t, edits (reserve k (graph E t)) (reserve k (graph E (t+1))) ≤ 4 ∧
      edits (extra k (graph E t)) (extra k (graph E (t+1))) ≤ 1 ∧
      (a t).book.card ≤ 10*n) ∧
    n^p*(bad U fun xs => ∀ i∈I, Both (graph E i) (a i).w k (a i).width (seed x xs k)).card ≤ U.card := by
  intro n x U
  have n2 : 2 ≤ Fintype.card V := by omega
  refine ⟨fun i => ?_,Align.observed n2 l _ (fun i => at_time n9 (a i) (h i) x)⟩
  have z := pay_step (graph E i) k (E i)
  exact ⟨z.1,z.2,size_ok n2 (a i)⟩
end DynamicSpanners.Density
