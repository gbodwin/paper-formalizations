import Better.Combine
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Combinatorics.SimpleGraph.Finite

namespace Better
open Finset
variable {V : Type*}

theorem threshold {n p : ℕ} (hn : 0 < n) (hp : 0 < p) :
    ∃ E : ℕ, 0 < E ∧ p ≤ E^3 ∧ p^2 ≤ n*E^3 ∧ n*E^3 ≤ 8*(n*p+p^2) := by
  have good : ∃ e : ℕ, n*p+p^2 ≤ n*e^3 := by
    refine ⟨n*p+p^2, (Nat.le_self_pow (by decide : 3 ≠ 0) _).trans ?_⟩
    exact Nat.le_mul_of_pos_left _ hn
  let E := Nat.find good
  have h : n*p+p^2 ≤ n*E^3 := Nat.find_spec good
  have a : p ≤ E^3 := Nat.le_of_mul_le_mul_left ((Nat.le_add_right _ _).trans h) hn
  have pos : 0 < E := by
    by_contra! he
    rw [Nat.eq_zero_of_le_zero he] at a
    simp at a
    omega
  refine ⟨E,pos,a,(Nat.le_add_left _ _).trans h,?_⟩
  by_cases one : E = 1
  · rw [one]
    have k := Nat.le_mul_of_pos_right n hp
    nlinarith
  have prev : n*(E-1)^3 < n*p+p^2 := Nat.lt_of_not_ge
    (Nat.find_min good (show E-1 < E by omega))
  have ee : E ≤ 2*(E-1) := by omega
  calc
    _ ≤ n*(2*(E-1))^3 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ee _)
    _ = 8*(n*(E-1)^3) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ prev.le

theorem upper_arcs [Fintype V] {G : Arcs V} (hs : Symm G) (P : Arcs V) :
    ∃ K ⊆ G, Symm K ∧ Preserves G K P ∧
      K.card^3 ≤ 36^3 * ((Fintype.card V)^2 * P.card^2 + (Fintype.card V)^3 * P.card) := by
  by_cases hp : 0 < P.card
  · obtain ⟨q,_⟩ := card_pos.mp hp
    have hn : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨q.1⟩
    obtain ⟨E,pos,a,b,c⟩ := threshold hn hp
    obtain ⟨K,le,sy,hp',cnt⟩ := iterate hs pos a b P
    refine ⟨K,le,sy,hp',?_⟩
    have k : K.card ≤ 18*Fintype.card V*E := by
      apply Nat.le_of_mul_le_mul_left _ hp
      exact cnt.trans (by ring_nf; exact le_rfl)
    calc
      _ ≤ (18*Fintype.card V*E)^3 := Nat.pow_le_pow_left k _
      _ = (18^3*(Fintype.card V)^2)*(Fintype.card V*E^3) := by ring
      _ ≤ _ := (Nat.mul_le_mul_left _ c).trans (by ring_nf; exact le_rfl)
  · have ep := card_eq_zero.mp (Nat.eq_zero_of_not_pos hp)
    subst P
    exact ⟨∅,empty_subset _,by simp [Symm],by simp [Preserves],by simp⟩

noncomputable def arcs [Fintype V] (G : SimpleGraph V) : Arcs V := by
  classical
  exact univ.filter (fun e => G.Adj e.1 e.2)

@[simp] theorem mem_arcs [Fintype V] {G : SimpleGraph V} {x y : V} :
    (x,y) ∈ arcs G ↔ G.Adj x y := by classical simp [arcs]

theorem walk_bound {K : Arcs V} {H : SimpleGraph V}
    (adj : ∀ x y, (x,y) ∈ K → H.Adj x y) {x y : V} {m : ℕ} (w : Walk K x y m) :
    H.edist x y ≤ m := by
  have step (i : ℕ) (hi : i ≤ m) : H.edist x (w.atV i) ≤ i := by
    induction i with
    | zero => simp [w.first]
    | succ i ih =>
      have e := SimpleGraph.edist_eq_one_iff_adj.mpr (adj _ _ (w.step i hi))
      have t := H.edist_triangle (u := x) (v := w.atV i) (w := w.atV (i+1))
      rw [e] at t
      simpa using t.trans (add_le_add (ih (by omega)) (le_refl (1 : ℕ∞)))
  simpa only [w.last] using step m le_rfl

/-- Theorems 2 and 10, with a uniform explicit constant. Distances are
extended natural numbers, so this includes disconnected input graphs. -/
theorem theorem_two [Fintype V] (G : SimpleGraph V) (P : Finset (V × V)) :
    ∃ H : SimpleGraph V, H ≤ G ∧ (∀ q ∈ P, H.edist q.1 q.2 = G.edist q.1 q.2) ∧
      H.edgeSet.ncard^3 ≤ 36^3 * ((Fintype.card V)^2 * P.card^2 +
        (Fintype.card V)^3 * P.card) := by
  classical
  have hs : Symm (arcs G) := fun _ _ h => mem_arcs.mpr (mem_arcs.mp h).symm
  obtain ⟨K,le,sy,hp,cnt⟩ := upper_arcs hs P
  let H : SimpleGraph V := {
    Adj := fun x y => (x,y) ∈ K
    symm := ⟨fun _ _ h => sy h⟩
    loopless := ⟨fun _ h => (mem_arcs.mp (le h)).ne rfl⟩ }
  have sub : H ≤ G := fun _ _ h => mem_arcs.mp (le h)
  refine ⟨H,sub,?_,?_⟩
  · intro q hq
    refine le_antisymm ?_ (SimpleGraph.edist_anti sub)
    by_cases r : G.Reachable q.1 q.2
    · obtain ⟨w,eq⟩ := r.exists_walk_length_eq_edist
      let u : Walk (arcs G) q.1 q.2 w.length :=
        ⟨w.getVert,w.getVert_zero,w.getVert_length,fun _ hi => mem_arcs.mpr (w.adj_getVert_succ hi)⟩
      obtain ⟨m,sh,⟨v⟩⟩ := hp q hq ⟨_,⟨u⟩⟩
      rw [← eq]
      exact le_trans (walk_bound (H := H) (fun _ _ h => h) v) (ENat.natCast_le_natCast.mpr (sh u))
    · rw [SimpleGraph.edist_eq_top_of_not_reachable r]
      exact le_top
  · have cover : H.edgeSet ⊆ (fun e : V × V => s(e.1,e.2)) '' (K : Set (V × V)) := by
      intro e
      induction e using Sym2.inductionOn with
      | _ x y => exact fun h => ⟨(x,y),(H.mem_edgeSet).mp h,rfl⟩
    have bd : H.edgeSet.ncard ≤ K.card := by
      simpa using (Set.ncard_le_ncard cover).trans Set.ncard_image_le
    exact (Nat.pow_le_pow_left bd _).trans cnt
end Better
