import MLWAS.RealLabels
namespace MLWAS.Continuous
open Finset
noncomputable section
open scoped Classical
variable {V : Type} {G : Graph V} {H F K : Edges V} {x y z : V}
  {S : Finset V} {d t i j : ℝ} {a b k c N : ℕ} {D : Trip G}
open Repair (hits bits imageOf avoids smallSets small_count small_mem pow_bits avoid_card
  hits_le in_avoid repeat_bound union_bound hubBits sample_size sample_sub Weights)

variable [Fintype V] {draw : Fin N → Sym2 V} {B : ℕ}

theorem pays_aux (sub : K ⊆ G.E) (m : Miss H D) {p : ℝ} (r : Paid G K (toll H D) x y d p)
    (pre : Walk G G.E D.x x i) (endp : y = D.y) (bd : i+d ≤ limit D) :
    potential H D y (i+d) ≤ potential H D x i + p := by
  induction r generalizing i with
  | zero => simp
  | @more x y z l p e r ih =>
    have pr := pre.append (Walk.edge (sub e))
    have suffix := (paid_walk r).mono sub
    have lpos := nonneg sub (paid_walk r)
    have epos := (G.bounds _ (sub e)).1
    subst z
    have u : Live D x i :=
      ⟨by linarith,⟨_,le_rfl,pre⟩,⟨_,by linarith,(Walk.cons (sub e) suffix).rev⟩⟩
    have v : Live D y (i+G.w s(x,y)) :=
      ⟨by linarith,⟨_,le_rfl,pr⟩,⟨_,by linarith,suffix.rev⟩⟩
    have h := rise pre m u v (sub e) rfl
    have l' := ih pr rfl (by linarith)
    rw [← add_assoc]
    linarith

theorem pays (sub : K ⊆ G.E) (m : Miss H D) {p : ℝ} (r : Paid G K (toll H D) D.x D.y d p)
    (bd : d ≤ limit D) : 1 ≤ p := by
  have q := pays_aux sub m r (.nil _) rfl (by linarith)
  rwa [zero_add,atEnd m bd ((paid_walk r).mono sub),atStart,zero_add] at q

def Reliable (G : Graph V) (draw : Fin N → Sym2 V) (c B : ℕ) (H : Edges V) :=
  ∀ j < levels G, ∀ R : Finset (Label G), R.card ≤ B*width G*scale j →
    Disjoint (cut G R) H → levels G * c * hits draw (cut G R) < N * scale j

theorem fee_sum (H : Edges V) (D : Trip G) (draw : Fin N → Sym2 V) (j : ℕ) :
    ∑ i, band H D j (draw i) =
      (hits draw (cut G (labels H D (scale j))) : ℝ) / scale j := by
  unfold band hits
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one_div]
  congr 3
  ext
  simp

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


end
end MLWAS.Continuous

