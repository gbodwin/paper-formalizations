import Far29
set_option autoImplicit false
open Hierarchy Modular21 Periodic61 Unequal Terminal
open scoped Classical
noncomputable section
namespace Tower
variable {l t γ r d h D : ℕ} {V X Y : Type} (F J : Alphabet l)
  (P : Unequal.Ports F J V)


namespace Steiner
open Upper Finset
variable {n m : ℕ} (G : Graph (Fin n)) (H : Net n m) {f : ℕ → ℝ}

theorem ride {T : Graph (Fin n)} {E : Dart m → Fin n} {L : List (Dart m)}
    {x y : Fin n} {B : ℝ}
    (w : Goes E x y L) (lim : (L.map (price H)).sum≤B)
    (paths : ∀ a, price H a≤B → ∃ d, Walk T.adj (E a) (E (flip a)) d ∧ (d:ℝ)≤price H a) :
    ∃ d, Walk T.adj x y d ∧ (d:ℝ)≤(L.map (price H)).sum := by
  induction w with
  | here => exact ⟨0,.nil _,by simp⟩
  | @step a y L _ ih =>
    simp only [List.map_cons,List.sum_cons] at lim ⊢
    have p : 0 ≤ (L.map (price H)).sum := List.sum_nonneg fun i hi => by
      obtain ⟨b,_,rfl⟩ := List.mem_map.mp hi
      exact H.pos b.1
    obtain ⟨d,w,g⟩ := paths a (by linarith)
    have : 0 ≤ price H a := H.pos _
    obtain ⟨d',w',g'⟩ := ih (by linarith)
    exact ⟨_,w.join w',by rw [Nat.cast_add];exact add_le_add g g'⟩

theorem expand (e : Approximates G H f) (onto : Function.Surjective H.port) (d : ℕ) :
    ∃ D : Edges (Fin n), D.card ≤ 2*m*⌊f d⌋₊ ∧
      ∀ x y, Shortest G x y d →
        ∃ i, Walk (subgraph G D).adj x y i ∧ (i:ℝ)≤f d := by
  let p := Equiv.ofBijective H.port ⟨H.port.injective,onto⟩
  let E := p.symm ∘ H.edge
  have one (a : Dart m) : ∃ D : Edges (Fin n), D.card ≤ ⌊f d⌋₊ ∧ (price H a≤f d →
      ∃ i, Walk (subgraph G D).adj (E a) (E (flip a)) i ∧ (i:ℝ)≤price H a) := by
    by_cases g : price H a≤f d
    · have l : Goes H.edge (H.port (E a)) (H.port (E (flip a))) [a] := by
        change Goes H.edge (p (p.symm _)) (p (p.symm _)) _
        rw [p.apply_symm_apply,p.apply_symm_apply]
        exact .step _ (.here _)
      obtain ⟨k,r,s⟩ := e.lower _ _ _ l
      simp only [List.map_singleton,List.sum_singleton] at s
      obtain ⟨D,b,i,w,z⟩ := path_set r
      exact ⟨D,b.trans (Nat.le_floor (s.trans g)),fun _ => ⟨i,w,(Nat.cast_le.mpr z).trans s⟩⟩
    exact ⟨∅,by simp,fun h => (g h).elim⟩
  choose D b h using one
  refine ⟨univ.biUnion D,?_,?_⟩
  · have c : (univ : Finset (Dart m)).card=2*m := by simp [Dart,Nat.mul_comm]
    rw [← c];apply card_biUnion_le_card_mul;exact fun a _ => b a
  intro x y j
  obtain ⟨L,r,s⟩ := e.upper x y d j
  have r' : Goes E x y L := by
    have u := r.map p.symm
    change Goes E (p.symm (p x)) (p.symm (p y)) L at u
    simpa only [Equiv.symm_apply_apply] using u
  obtain ⟨i,w,g⟩ := ride H (T:=subgraph G (univ.biUnion D)) r' s (fun a k => by
    obtain ⟨u,v,o⟩ := h a k
    exact ⟨u,v.mono (Upper.mono (subset_biUnion_of_mem D (mem_univ a))),o⟩)
  exact ⟨_,w,g.trans s⟩
end Steiner
end Tower
end
