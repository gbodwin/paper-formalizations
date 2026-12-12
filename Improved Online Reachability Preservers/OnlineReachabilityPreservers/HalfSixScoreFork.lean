import OnlineReachabilityPreservers.HalfSixScoreGap

/-! Adaptive partitions of score intervals by disjoint subintervals. -/

set_option autoImplicit false
namespace OnlineReachabilityPreservers
open Finset
local notation "Before" => SourceAudit.BeforeIn
variable {X : Type*}

/-- A binary tree of intervals. Children lie inside the parent and
are disjoint in the half-open convention (a,b]. -/
def ScoreFork (S : X → Prop) (a b : X → ℕ) : ℕ → X → Prop
  | 0, x => S x
  | h+1, x => S x ∧ ∃ y z, a x ≤ a y ∧ b y ≤ a z ∧ b z ≤ b x ∧
      ScoreFork S a b h y ∧ ScoreFork S a b h z

/-- Height h forces a span of at least 2^h fine blocks. -/
theorem ScoreFork.width {S : X → Prop} {a b : X → ℕ}
    (strict : ∀ x, S x → a x < b x) {h x} (hit : ScoreFork S a b h x) :
    a x + 2^h ≤ b x := by
  induction h generalizing x with
  | zero => simpa using strict x hit
  | succ h ih =>
    obtain ⟨_,y,z,lo,mid,hi,left,right⟩ := hit
    have := ih left
    have := ih right
    rw [pow_succ]
    omega

private inductive ChainEnds (S : X → Prop) (a b : X → ℕ) : ℕ → ℕ → Prop
  | nil (t) : ChainEnds S a b t 0
  | step {x t k} : S x → b x ≤ t → ChainEnds S a b (a x) k → ChainEnds S a b t (k+1)

private theorem exists_chain_rank (S : X → Prop) (a b : X → ℕ)
    (strict : ∀ x, S x → a x < b x) :
    ∃ f : ℕ → ℕ, Monotone f ∧ (∀ x, S x → f (a x) < f (b x)) ∧
      ∀ l r, f l + 2 < f r → ∃ y z, l ≤ a y ∧ b y ≤ a z ∧ b z ≤ r ∧ S y ∧ S z := by
  classical
  let f (t : ℕ) := Nat.findGreatest (ChainEnds S a b t) t
  have bound {t k} (c : ChainEnds S a b t k) : k ≤ t := by
    induction c with
    | nil => omega
    | step hit le _ ih => exact (ih.trans_lt (strict _ hit)).trans_le le
  have top {t k} (c : ChainEnds S a b t k) : k ≤ f t :=
    Nat.le_findGreatest (bound c) c
  have attain (t) : ChainEnds S a b t (f t) :=
    Nat.findGreatest_spec (Nat.zero_le t) (.nil _)
  have mono : Monotone f := by
    intro l r le
    suffices ∀ k, ChainEnds S a b l k → k ≤ f r from this _ (attain _)
    rintro k (_ | ⟨hit,lt,chain⟩)
    · omega
    · exact top (.step hit (lt.trans le) chain)
  have last {t k} (c : ChainEnds S a b t k) (pos : 0 < k) :
      ∃ x, S x ∧ b x ≤ t ∧ ChainEnds S a b (a x) (k-1) := by
    cases c with
    | nil => omega
    | step hit le prev => exact ⟨_,hit,le,prev⟩
  refine ⟨f,mono,fun x hit => top (.step hit le_rfl (attain _)),?_⟩
  intro l r high
  obtain ⟨z,hz,zr,c⟩ := last (attain r) (by omega)
  obtain ⟨y,hy,yz,d⟩ := last c (by omega)
  have lo := top d
  exact ⟨y,z,le_of_not_gt (fun lt => by have := mono lt.le; omega),yz,zr,hy,hz⟩

private theorem fork_mem {S : X → Prop} {a b : X → ℕ} {h x} (hit : ScoreFork S a b h x) :
    S x := by
  cases h with
  | zero => exact hit
  | succ => exact hit.1

/-- On one layer of the binary trees, an adaptive monotone change of
coordinates makes every gap one or two, even at unrelated raw scales. -/
theorem exists_score_fork_partition (S : X → Prop) (a b : X → ℕ)
    (strict : ∀ x, S x → a x < b x) (h : ℕ) :
    ∃ f : ℕ → ℕ, Monotone f ∧ ∀ x, ScoreFork S a b h x → ¬ ScoreFork S a b (h+1) x →
      f (b x) = f (a x) + 1 ∨ f (b x) = f (a x) + 2 := by
  obtain ⟨f,mono,lo,hi⟩ := exists_chain_rank (ScoreFork S a b h) a b
    (fun x hit => strict x (fork_mem hit))
  refine ⟨f,mono,?_⟩
  intro x hit off
  have := lo x hit
  have bound : f (b x) ≤ f (a x) + 2 := by
    by_contra! high
    exact off ⟨fork_mem hit,hi _ _ high⟩
  omega

open scoped Classical in
private theorem layer_size (s : Finset X) (P : ℕ → X → Prop) (H : ℕ) :
    ∃ h ≤ H, (s.filter (P 0)).card ≤
      H * (s.filter fun x => P h x ∧ ¬ P (h+1) x).card + (s.filter (P H)).card := by
  classical
  induction H with
  | zero => exact ⟨0,le_rfl,by simp⟩
  | succ H ih =>
    obtain ⟨h,bound,old⟩ := ih
    let size (k) := (s.filter fun x => P k x ∧ ¬ P (k+1) x).card
    have cover : s.filter (P H) ⊆ (s.filter fun x => P H x ∧ ¬ P (H+1) x) ∪ s.filter (P (H+1)) := by
      intro x hx
      obtain ⟨on,hit⟩ := mem_filter.mp hx
      by_cases c : P (H+1) x
      · exact mem_union.mpr (.inr (mem_filter.mpr ⟨on,c⟩))
      exact mem_union.mpr (.inl (mem_filter.mpr ⟨on,hit,c⟩))
    have step := old.trans (Nat.add_le_add_left ((card_le_card cover).trans (card_union_le _ _)) _)
    rw [← add_assoc] at step
    rcases le_total (size h) (size H) with le | le
    · refine ⟨H,by omega,step.trans (Nat.add_le_add_right ?_ _)⟩
      rw [Nat.succ_mul]
      exact Nat.add_le_add_right (Nat.mul_le_mul_left _ le) _
    · refine ⟨h,by omega,step.trans (Nat.add_le_add_right ?_ _)⟩
      rw [Nat.succ_mul]
      exact Nat.add_le_add_left le _

variable {n p : ℕ}

open scoped Classical in
/-- Compatible endpoints are always counted. For other endpoints
count those that cannot root a binary interval tree of height H. -/
noncomputable def shallowRowScores (rows : Fin p → List (Fin n)) (i : Fin p) (L H : ℕ) :=
  (rows i).toFinset.filter fun x => ¬ ScoreFork
    (fun y => y ∈ (rows i).toFinset ∧ y ∉ compatibleRowEndpoints rows i L)
    (fun y => rowStartRank rows i (RowArcStart rows i y) / L)
    (fun y => rowStartRank rows i (RowEarlyStart rows i y) / L) H x

/-- Either compatible endpoints or one layer accounts for at least
one part in H+1 of the shallow endpoints on the row. -/
theorem halfSixRowPacking_of_shallow_scores {rows : Fin p → List (Fin n)}
    (free : HalfBridgeFree (Before rows) 6)
    (unique : ∀ ⦃i j x y⦄, i ≠ j → x ∈ rows i → x ∈ rows j → y ∈ rows i → y ∈ rows j → x = y)
    (safe : ∀ P z B, ¬ SharedDeparture rows P z B) {i : Fin p}
    (simple : (rows i).Nodup) {L : ℕ} (pos : 0 < L) (H r : ℕ) :
    HalfSixRowPacking rows i L 2 (50*(r*(H+1))) (r * (shallowRowScores rows i L H).card) := by
  classical
  let s := (rows i).toFinset
  let C := compatibleRowEndpoints rows i L
  let S (x) := x ∈ s ∧ x ∉ C
  let a (x) := rowStartRank rows i (RowArcStart rows i x) / L
  let b (x) := rowStartRank rows i (RowEarlyStart rows i x) / L
  let P := ScoreFork S a b
  have strict (x) (hx : S x) : a x < b x := by
    have early : 0 < rowStartRank rows i (RowEarlyStart rows i x) :=
      Nat.pos_of_ne_zero fun eq => hx.2 (mem_filter.mpr ⟨hx.1,.inr (.inl eq)⟩)
    exact lt_of_le_of_ne (Nat.div_le_div_right (rowArcRank_le_earlyRank free unique safe early))
      (fun eq => hx.2 (mem_filter.mpr ⟨hx.1,.inr (.inr eq)⟩))
  obtain ⟨h,_,large⟩ := layer_size s P H
  let t := s.filter fun x => P h x ∧ ¬ P (h+1) x
  have total : s.card ≤ C.card + (s.filter (P 0)).card := by
    refine (card_le_card (show s ⊆ C ∪ s.filter (P 0) from ?_)).trans (card_union_le ..)
    intro x hx
    by_cases hit : x ∈ C
    · exact mem_union.mpr (.inl hit)
    exact mem_union.mpr (.inr (mem_filter.mpr ⟨hx,show S x from ⟨hx,hit⟩⟩))
  have split : (s.filter (P H)).card + (shallowRowScores rows i L H).card = s.card :=
    card_filter_add_card_filter_not (s := s) (P H)
  change _ ≤ H*t.card + _ at large
  rcases le_total t.card C.card with le | le
  · have mass : (shallowRowScores rows i L H).card ≤ (H+1)*C.card := by
      have := Nat.mul_le_mul_left H le
      rw [Nat.succ_mul]
      omega
    have scaled := Nat.mul_le_mul_left r mass
    rw [← mul_assoc] at scaled
    obtain ⟨q,fit,pieces,inside,disj,width,keep,arc,river⟩ :=
      halfSixRowPacking_of_compatible_endpoints simple pos scaled
    exact ⟨q,fit,pieces,inside,disj,width,keep.trans (Nat.mul_le_mul_right _ (by omega)),arc,river⟩
  · have mass : (shallowRowScores rows i L H).card ≤ (H+1)*t.card := by
      rw [Nat.succ_mul]
      omega
    have scaled := Nat.mul_le_mul_left r mass
    rw [← mul_assoc] at scaled
    obtain ⟨f,mono,off⟩ := exists_score_fork_partition S a b strict h
    have packed := halfSixRowPacking_of_two_offsets simple pos t (filter_subset ..) scaled f mono
      (fun x hx => off x (mem_filter.mp hx).2.1 (mem_filter.mp hx).2.2)
    rwa [show 5*(r*(H+1)*2*5) = 50*(r*(H+1)) by omega] at packed

/-- Shallow scores need only cover a fixed fraction in aggregate.
The loss depends on the branching height, independent of raw scales. -/
theorem regularization_list_output_average_half_six_of_shallow_scores
    {r H : ℕ} (rows : Fin p → List (Fin n)) (simple : ∀ i, (rows i).Nodup)
    (free : HalfBridgeFree (Before rows) 6)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ ∑ i, (rows i).length)
    (long : p ≤ ∑ i, (rows i).length) (hr : 0 < r)
    (many : ∃ kept : Fin p → List (Fin n),
      (∀ i, (kept i).Sublist (rows i)) ∧
      (∀ ⦃i j x y⦄, i ≠ j → x ∈ kept i → x ∈ kept j → y ∈ kept i → y ∈ kept j → x = y) ∧
      (∀ P z B, ¬ SharedDeparture kept P z B) ∧
      (∑ i, (rows i).length) + (univ.filter fun i => rows i ≠ []).card ≤ 10 * (∑ i, (kept i).length) ∧
      (∑ i, (kept i).length) ≤ r * ∑ i,
        (shallowRowScores kept i ((∑ j, (rows j).length)/p) H).card) :
    let M := ∑ i, (rows i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 6 ∧
      M ≤ (768000*(4*(10*(50*(r*(H+1))))*6*(10*(50*(r*(H+1))))*6))*(∑ i, (clean i).length) ∧
      (∑ i, (clean i).length) ≤ M ∧ listOutputAverageCaps clean := by
  refine regularization_list_output_average_half_six_of_row_targets rows simple free hn hp dense long
    (by decide : 0 < 2) (by positivity : 0 < 50*(r*(H+1))) ?_
  obtain ⟨kept,sub,unique,safe,credit,h⟩ := many
  have ok : HalfBridgeFree (Before kept) 6 := localOrderAdmissible_of_sublist (half := true) simple sub free
  rw [mul_sum] at h
  exact ⟨kept,sub,unique,safe,credit,_,h,fun i => halfSixRowPacking_of_shallow_scores ok unique safe
    ((sub i).nodup (simple i)) (Nat.div_pos long hp) H r⟩

end OnlineReachabilityPreservers
