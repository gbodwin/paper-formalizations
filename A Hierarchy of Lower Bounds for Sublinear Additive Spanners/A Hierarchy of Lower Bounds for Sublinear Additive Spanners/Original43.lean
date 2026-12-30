import Cells43
set_option autoImplicit false
open Detour43
namespace Hierarchy.Hop.Weighted.Cells
variable {V : Type} {G : Weighted V} {K : ℕ} {x y : V} {a : ℤ}

def IsLong (A : Cells G K) (x y : V) := ∃ d, A.tag (d+1) x = A.tag (d+1) y ∧
  A.tag d x ≠ A.tag d y ∧ ¬ A.Link d (A.tag d x) (A.tag d y)

variable (A : Cells G K) (L : G.Line x y a)
  (s : ∀ t, G.Path x y t → a ≤ G.cost x y t)

include s in
theorem inject {i j : ℕ} (hi : i ≤ L.len) (hj : j ≤ L.len) (e : L.v i = L.v j) :
    i=j := by
  rcases lt_trichotomy i j with h|h|h
  · exact (L.simple s h hj e).elim
  · exact h
  exact (L.simple s h hi e.symm).elim

def trace (s : ∀ t, G.Path x y t → a ≤ G.cost x y t) : Trace L.len where
  tag d i := A.tag d (L.v i)
  link := A.Link
  bottom _ _ hi hj e := inject L s hi hj (A.atom e)
  crossing d i j hi hj h u := ⟨u,L.v i,L.v j,(L.unit hi hj h).1,rfl,rfl⟩
  triangle := A.triangle
  unique d i j g h e b c := by
    have p := (L.unit (show i ≤ L.len by omega) (show i+1 ≤ L.len by omega) (Or.inl rfl)).1
    have q := (L.unit (show j ≤ L.len by omega) (show j+1 ≤ L.len by omega) (Or.inl rfl)).1
    exact L.simple s (show i < j+1 by omega) h (A.bridge p (Or.symm q) e c b)
  port d w i j z hw hi hj hz p q u v e f :=
    A.turn (Or.symm (L.unit hw hi p).1) (L.unit hi hz q).1
      (fun r => u (inject L s hw hz r)) (fun r => v (inject L s hi hj r)) (Ne.symm e) f

theorem converts : G.Converts A.IsLong K := by
  intro u v n h
  obtain ⟨M⟩ := line h.1
  have q := M.pay h.2 (A.trace M h.2) (B:=A.IsLong) (fun _ _ l => l)
    (compress _ K (fun j _ => A.root _ _)) (Nat.zero_le _) le_rfl
  have e := G.nonnegative h.1
  rwa [Line.delta,M.zero,M.total,sub_zero,abs_of_nonneg e,M.first,M.last] at q

/-- Lemma 4.3 for every finite hopset built on a layered substitution
with sibling bridge and port assignments. The cost is the original
weighted metric, for both orientations and arbitrary reachable pairs. -/
theorem lemma43 {H : Finset (V × V)} {β : ℕ} {ε : ℝ} (h : G.Hopset H β ε) :
    ∃ D : Finset (V × V), D.card ≤ 2*H.card ∧ (∀ e ∈ D, A.IsLong e.1 e.2) ∧
      G.Hopset D ((2*K+1)*β) ε := convertHopset A.converts h
end Hierarchy.Hop.Weighted.Cells
