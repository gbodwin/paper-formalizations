import Necessary
namespace MLWAS.Spending
open Finset Layer
open scoped Classical
noncomputable section
variable {V : Type} {G : Graph V} {H F K J : Edges V} {x y : V} {A : Family V}
  {D : Edges V} {S : Finset V} {d r : ℕ}

/-- A condition on the input and seed alone. -/
def Small (G : Graph V) (S : Finset V) (J : Edges V) (r : ℕ) :=
  ∀ x ∈ S, ∀ y ∈ S, x ≠ y → (∃ d, Walk G G.E x y d) →
    ∃ d F, F ⊆ G.E ∧ Trace G x y d F ∧ Short G x y d ∧ (F \ J).card ≤ r

theorem limited (p : Ready G A H) (sub : F ⊆ G.E) (short : Short G x y d)
    (a : x ∈ S) (b : y ∈ S) (small : (F \ H).card ≤ r) :
    (buy G A H F x y d).card + (reached G A S H).card*r ≤
    H.card + (reached G A S (buy G A H F x y d)).card*r := by
  unfold buy
  split
  next h =>
    have q : (F \ H).card ≤ (value G A H F x y d).card*r := by
      by_cases z : (value G A H F x y d).card = 0
      · simpa [z] using h
      exact small.trans (Nat.le_mul_of_pos_left r (Nat.pos_of_ne_zero z))
    have u := q.trans (Nat.mul_le_mul_right _ (charge p sub short a b))
    have j := card_sdiff_add_card_eq_card (reached_mono (G:=G) (A:=A) (S:=S)
      (subset_union_left (s₁:=H) (s₂:=F)))
    have e := card_sdiff_add_card F H
    rw [union_comm] at e
    rw [← j, Nat.add_mul]
    omega
  exact le_rfl

theorem replay (old : Process G A F D K) (inc : D ⊆ requests S)
    (sm : Small G S J r) (seed : J ⊆ H) (p : Ready G A H) :
    ∃ M, Process G A H D M ∧ M.card + (reached G A S H).card*r ≤
      H.card + (reached G A S M).card*r := by
  induction old generalizing H with
  | stop => exact ⟨_,.stop _,le_rfl⟩
  | skip n miss _ ih =>
    obtain ⟨M,run,c⟩ := ih ((subset_insert ..).trans inc) seed p
    exact ⟨M,.skip n miss run,c⟩
  | @next _ _ _ x y d _ n sub t _ _ ih =>
    have m := inc (mem_insert_self ..)
    obtain ⟨a,b⟩ := ends m
    have ne : x ≠ y := by
      obtain ⟨⟨i,j⟩,mem,e⟩ := mem_image.mp m
      have q : i ≠ j := (mem_filter.mp mem).2
      rcases Sym2.eq_iff.mp e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact q
      exact q.symm
    obtain ⟨k,U,s,w,l,c⟩ := sm x a y b ne ⟨d,t.walk.mono sub⟩
    obtain ⟨⟨g,v,_⟩,_⟩ := bought p s l w a b
    obtain ⟨M,run,u⟩ := ih ((subset_insert ..).trans inc) (seed.trans g) v
    have little : (U \ H).card ≤ r := by
      apply le_trans _ c
      exact card_le_card (sdiff_subset_sdiff Subset.rfl seed)
    have q := limited p s l a b little
    exact ⟨M,.next n s w l run,by omega⟩

variable [Fintype V]

theorem tie_bound (ht : 0 < printed G S) (ph : Phase G (printed G S) univ A J)
    (sm : Small G S J r) (hr : 1 ≤ r) :
    ∃ M, Process G A J (requests S) M ∧ Spans G M (2*G.W) S ∧
      (M.card:ℝ) ≤ (12*Fintype.card V*Real.sqrt ((S.card:ℝ)*G.W))*r := by
  obtain ⟨sub,diam,miss⟩ := ph.valid
  have ready : Ready G A J := ⟨sub,diam,fun a => miss a (mem_univ _)⟩
  obtain ⟨K,old,_⟩ := Layer.extend G A J (requests S)
  obtain ⟨M,run,hi⟩ := replay old Subset.rfl sm Subset.rfl ready
  obtain ⟨_,_,ok,_⟩ := original ht ph run
  obtain ⟨clusters,init⟩ := ph.count
  rw [card_univ] at clusters init
  let t := printed G S
  let n := Fintype.card V
  let m := n*t+n*(t+1)+S.card*A.card*(2*G.W+1)
  have l : (reached G A S M).card ≤ S.card * A.card * (2*G.W+1) := by
    apply (card_filter_le ..).trans
    simp [slots]
  have num : M.card ≤ m*r := by
    apply (Nat.le_add_right ..).trans (hi.trans _)
    unfold m
    rw [Nat.add_mul]
    exact Nat.add_le_add (init.trans (Nat.le_mul_of_pos_right _ hr)) (Nat.mul_le_mul_right _ l)
  have bd : m*t ≤ n*(t*t+(t+1)*t+S.card*(2*G.W+1)) := by
    unfold m
    rw [Nat.mul_add n _ (S.card * _), Nat.add_mul _ (S.card * _ * _)]
    apply Nat.add_le_add
    · exact le_of_eq (by ring)
    · convert Nat.mul_le_mul_right (S.card*(2*G.W+1)) clusters using 1
      ring
  refine ⟨M,run,ok,?_⟩
  apply (Nat.cast_le.mpr num).trans
  rw [Nat.cast_mul]
  exact mul_le_mul_of_nonneg_right (price ht bd) (by positivity)
end
end MLWAS.Spending
