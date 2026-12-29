import MLWAS.Draws
namespace MLWAS.Repair
open Finset
noncomputable section
open scoped Classical
variable {V : Type} {G : Graph V} {H F K : Edges V} {x y z : V}
  {S : Finset V} {d t i j a b k c N : ℕ} {D : Trip G}

theorem union_bound {α β : Type} [DecidableEq β] (T : Finset α) (events : α → Finset β)
    {f n : ℕ} (bound : ∀ u ∈ T, (events u).card * (f*T.card) ≤ n) :
    (T.biUnion events).card * f ≤ n := by
  rcases T.eq_empty_or_nonempty with e|h
  · simp [e]
  apply Nat.le_of_mul_le_mul_right _ (card_pos.mpr h)
  rw [mul_assoc,mul_comm n]
  apply (Nat.mul_le_mul_right _ card_biUnion_le).trans
  rw [sum_mul]
  simpa only [smul_eq_mul] using sum_le_card_nsmul T
    (fun a => (events a).card * (f*T.card)) n bound

theorem hits_le {α : Type} (f : Fin N → α) (U : Finset α) : hits f U ≤ N := by
  unfold hits
  exact (card_filter_le ..).trans (by simp)

theorem in_avoid {α : Type} (f : Fin N → α) (U : Finset α)
    (w : Fin k → Fin N) (h : Disjoint U (imageOf f w)) : w ∈ avoids f k U :=
  mem_filter.mpr ⟨mem_univ _,h⟩

variable [Fintype V] {B : ℕ} {draw : Fin N → Sym2 V}

def codeBits (G : Graph V) := bits (2*levels G * (2*(Fintype.card (Label G)+1)))
def reps (G : Graph V) (B c : ℕ) := 2*(levels G*c)*(codeBits G*(B*width G))

def bad (G : Graph V) (draw : Fin N → Sym2 V) (B c j : ℕ) (R : Finset (Label G)) :=
  if N * scale j ≤ levels G*c*hits draw (cut G R) then
    avoids draw (reps G B c) (cut G R)
  else ∅

theorem factor (G : Graph V) {m : ℕ} (h : 0 < m) :
    2*levels G*(smallSets (Label G) m).card ≤ 2^(codeBits G*m) := by
  let a := 2*levels G
  let b := 2*(Fintype.card (Label G)+1)
  have p : 0 < levels G := Nat.succ_pos _
  have l : a ≤ a^m := by
    have q : 0 < a := by unfold a; positivity
    simpa only [pow_one] using Nat.pow_le_pow_right q (show 1 ≤ m from h)
  apply (Nat.mul_le_mul l (small_count ..)).trans
  rw [← mul_pow,pow_mul]
  exact Nat.pow_le_pow_left (pow_bits _).le _

def badStage (G : Graph V) (draw : Fin N → Sym2 V) (B c j : ℕ) :=
  (smallSets (Label G) (B*width G*scale j)).biUnion (bad G draw B c j)

theorem bad_count (hn : 0 < N) (hp : 0 < B) (G : Graph V) (draw : Fin N → Sym2 V)
    (c j : ℕ) :
    (badStage G draw B c j).card * (2*levels G) ≤ N^reps G B c := by
  refine union_bound (smallSets (Label G) (B*width G*scale j)) (bad G draw B c j) (f := 2*levels G) (n := N^reps G B c) ?_
  intro R _
  unfold bad
  split
  next heavy =>
    have sc : 0 < scale j := by unfold scale; positivity
    have w : 0 < width G := Nat.succ_pos _
    have mm : hits draw (cut G R) ≤ N := by
      exact hits_le ..
    have lhs := avoid_card draw (reps G B c) (cut G R)
    rw [Fintype.card_fin] at lhs
    apply (Nat.mul_le_mul lhs (factor G (m := B*width G*scale j) (by positivity))).trans
    rw [← mul_assoc (codeBits G)]
    exact repeat_bound mm heavy sc hn
  next => simp

def failures (G : Graph V) (draw : Fin N → Sym2 V) (B c : ℕ) :=
  (range (levels G)).biUnion (badStage G draw B c)

/-- At most half the ordered sequences fail. This union bound covers labels
    chosen *after* the edge sample is seen. -/
theorem reliable_draw (hn : 0 < N) (hp : 0 < B) (G : Graph V) (draw : Fin N → Sym2 V)
    (c : ℕ) :
    (failures G draw B c).card * 2 ≤ N^reps G B c ∧
    ∀ w : Fin (reps G B c) → Fin N, w ∉ failures G draw B c →
      Reliable G draw c B (imageOf draw w) := by
  constructor
  · exact union_bound (range (levels G)) (badStage G draw B c) (f := 2) (n := N^reps G B c) fun j _ => by rw [card_range]; exact bad_count hn hp G draw c j
  · intro w hw j hj R hR miss
    by_contra! heavy
    apply hw
    refine mem_biUnion.mpr ⟨j,mem_range.mpr hj,mem_biUnion.mpr ⟨R,small_mem hR,?_⟩⟩
    rw [bad,ite_eq_left heavy]
    exact in_avoid _ _ _ miss

theorem reliable_exists (pl : Admissible G S c N draw) (hp : 0 < B) :
    ∃ w : Fin (reps G B c) → Fin N, Reliable G draw c B (imageOf draw w) := by
  obtain ⟨small,ok⟩ := reliable_draw pl.2.1 hp G draw c
  by_contra! h
  have e : (univ : Finset (Fin (reps G B c) → Fin N)) ⊆ failures G draw B c := by
    intro w _
    by_contra m
    exact h w (ok w m)
  have l := card_le_card e
  rw [card_univ,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin] at l
  have := Nat.pow_pos (n := reps G B c) pl.2.1
  omega

end
end MLWAS.Repair
