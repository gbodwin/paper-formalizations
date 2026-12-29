import MLWAS.RealDraws
namespace MLWAS.Continuous
open Finset
noncomputable section
open scoped Classical
variable {V : Type} {G : Graph V} {H F K : Edges V} {x y z : V}
  {S : Finset V} {d t i j : ℝ} {a b k c N : ℕ} {D : Trip G}
open Repair (hits bits imageOf avoids smallSets small_count small_mem pow_bits avoid_card
  hits_le in_avoid repeat_bound union_bound hubBits sample_size sample_sub Weights)


def candidates (G : Graph V) (H : Edges V) (x z : V) (k : ℕ) :=
  G.E.powerset.filter fun J => J.card ≤ 2*k ∧ ∃ t, Walk G (H ∪ J) x z t

def pathLen (G : Graph V) (J : Edges V) (x z : V) :=
  if h : J ⊆ G.E ∧ ∃ t, Walk G J x z t then (shortest h.1 h.2).choose else 0

theorem select_patch (G : Graph V) (H : Edges V) (x z : V) (k : ℕ) :
    ∃ J ⊆ G.E, J.card ≤ 2*k ∧ (H ⊆ G.E → ∀ i, Within G G.E x z i →
      need G H x z i ≤ 2*k → Within G (H ∪ J) x z i) := by
  let T := candidates G H x z k
  have mem (t : ℝ) (h : Within G G.E x z t) (a : need G H x z t ≤ 2*k) :
      patch G H x z t ∈ T := by
    obtain ⟨_,_,p⟩ := (patch_best H h).2.1
    exact mem_filter.mpr ⟨mem_powerset.mpr patch_sub,a,_,p⟩
  rcases T.eq_empty_or_nonempty with e|ne
  · refine ⟨∅,empty_subset _,by simp,?_⟩
    intro _ i h a
    have := mem i h a
    rw [e] at this
    contradiction
  obtain ⟨J,hJ,mini⟩ := exists_min_image T (fun K => pathLen G (H ∪ K) x z) ne
  obtain ⟨sj,cj,r⟩ := mem_filter.mp hJ
  have ss := mem_powerset.mp sj
  refine ⟨J,ss,cj,?_⟩
  intro sub i u a
  have l := mini _ (mem i u a)
  obtain ⟨t,lt,w⟩ := (patch_best H u).2.1
  have b := And.intro (union_subset sub ss) r
  have c := And.intro (union_subset sub (show patch G H x z i ⊆ G.E from patch_sub)) (show ∃ v, Walk G (H ∪ patch G H x z i) x z v from ⟨_,w⟩)
  dsimp only [pathLen] at l
  rw [dite_eq_left b,dite_eq_left c] at l
  exact ⟨_,l.trans (((shortest c.1 c.2).choose_spec.2 t w).trans lt),(shortest b.1 b.2).choose_spec.1⟩

def attachAll (G : Graph V) (H : Edges V) (S M : Finset V) (k : ℕ) :=
  (M ×ˢ S).biUnion fun p => (select_patch G H p.2 p.1 k).choose

variable {M : Finset V}

theorem attach_sub : attachAll G H S M k ⊆ G.E := by
  intro e he
  obtain ⟨p,_,h⟩ := mem_biUnion.mp he
  exact (select_patch G H p.2 p.1 k).choose_spec.1 h

theorem attach_card : (attachAll G H S M k).card ≤ M.card * S.card * (2*k) := by
  apply card_biUnion_le.trans
  conv_rhs => rw [← card_product,← smul_eq_mul]
  exact sum_le_card_nsmul _ _ _ fun p _ => (select_patch G H p.2 p.1 k).choose_spec.2.1

theorem route (sub : H ⊆ G.E) (h : H ⊆ K) (a : attachAll G H S M k ⊆ K)
    (hx : x ∈ S) (hz : z ∈ M) (ok : Within G G.E x z i)
    (cheap : need G H x z i ≤ 2*k) :
    Within G K x z i := by
  obtain ⟨t,l,r⟩ := (select_patch G H x z k).choose_spec.2.2 sub i ok cheap
  refine ⟨_,l,r.mono (union_subset h ?_)⟩
  exact fun _ m => a (mem_biUnion.mpr ⟨(z,x),mem_product.mpr ⟨hz,hx⟩,m⟩)

variable [Fintype V] {B U : ℕ} {T : Finset (Finset V)}
open Repair (greedy)
theorem cover_sets (th : ∀ A ∈ T, B*k ≤ A.card) (size : T.card ≤ Fintype.card V * Fintype.card V)
    (hk : 0 < k) (hb : 0 < B) (square : Fintype.card V ≤ B*U) :
    ∃ M : Finset V, M.card*k ≤ hubBits V*(2*U) ∧ ∀ A ∈ T, ∃ v ∈ M, v ∈ A := by
  rcases T.eq_empty_or_nonempty with e|ne
  · subst T; exact ⟨∅,by simp⟩
  obtain ⟨A,ha⟩ := ne
  have le := (th A ha).trans ((card_le_univ A).trans square)
  have kk := Nat.le_of_mul_le_mul_left le hb
  let u := U/k+1
  have hu : U ≤ u*k := (Nat.lt_mul_div_succ U hk).le.trans_eq (mul_comm ..)
  have hi : u*k ≤ 2*U := by
    unfold u; rw [Nat.add_mul,one_mul]
    have := Nat.div_mul_le_self U k
    omega
  have n : Fintype.card V ≤ u*(B*k) := square.trans
    ((Nat.mul_le_mul_left _ hu).trans_eq (by ring))
  obtain ⟨M,C,q,m,h⟩ := greedy th (by positivity) n (Nat.succ_pos _) (hubBits V)
  have bound : 2^(hubBits V)*C.card < 2^(hubBits V) :=
    (h.trans size).trans_lt (pow_bits _)
  have ce : C = ∅ := by
    by_contra he
    exact bound.not_ge (Nat.le_mul_of_pos_right _ (card_pos.mpr (nonempty_iff_ne_empty.mpr he)))
  refine ⟨M,(Nat.mul_le_mul_right k m).trans ?_,fun U hU => q.2 U hU (by simp [ce])⟩
  rw [Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ hi

def tasks (G : Graph V) (H : Edges V) (B k : ℕ) :=
  (((demandsReach G univ).attach.image fun e =>
    region H (demandTrip G univ e) k)).filter fun A => B*k ≤ A.card

theorem tasks_size (G : Graph V) (H : Edges V) (B k : ℕ) :
    (tasks G H B k).card ≤ Fintype.card V * Fintype.card V := by
  apply (card_filter_le ..).trans
  apply card_image_le.trans
  rw [card_attach]
  exact (card_le_univ _).trans (by simp)

theorem choose_hubs (G : Graph V) (H : Edges V) (b : 0 < B) {U : ℕ} (n : Fintype.card V ≤ B*U)
    (k : ℕ) (hk : 0 < k) :
    ∃ M : Finset V, M.card*k ≤ hubBits V*(2*U) ∧
      ∀ A ∈ tasks G H B k, ∃ z ∈ M, z ∈ A :=
  cover_sets (fun _ h => (mem_filter.mp h).2) (tasks_size ..) hk b n

structure Param (V : Type) [Fintype V] where
  B : ℕ
  pos : 0 < B
  U : ℕ
  sq : Fintype.card V ≤ B*U

def hubsAt (G : Graph V) (H : Edges V) (p : Param V) (j : ℕ) :=
  (choose_hubs G H p.pos p.sq (scale j) (by unfold scale; positivity)).choose

def finish (G : Graph V) (H : Edges V) (S : Finset V) (p : Param V) :=
  H ∪ (range (levels G)).biUnion fun j =>
    attachAll G H (active G S) (hubsAt G H p j) (scale j)

variable {p : Param V} {draw : Fin N → Sym2 V}

theorem finish_sub (sub : H ⊆ G.E) : finish G H S p ⊆ G.E := by
  refine union_subset sub ?_
  intro e he
  obtain ⟨j,_,h⟩ := mem_biUnion.mp he
  exact attach_sub h

theorem finish_size (G : Graph V) (H : Edges V) (S : Finset V) (p : Param V) :
    (finish G H S p).card ≤ H.card +
      levels G * (4*p.U*hubBits V*(active G S).card) := by
  apply (card_union_le ..).trans
  apply Nat.add_le_add_left
  apply card_biUnion_le.trans
  conv_rhs => rw [← card_range (levels G),← smul_eq_mul]
  apply sum_le_card_nsmul
  intro j _
  have h : (hubsAt G H p j).card*scale j ≤ hubBits V*(2*p.U) :=
    (choose_hubs G H p.pos p.sq (scale j) (by unfold scale; positivity)).choose_spec.1
  apply attach_card.trans
  convert Nat.mul_le_mul_right ((active G S).card*2) h using 1 <;> ring


end
end MLWAS.Continuous

