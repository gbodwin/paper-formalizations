import SparseV1.First
namespace SparseV1
open Finset SimpleGraph SlackSparsification
attribute [local instance] Classical.propDecidable

theorem all_hits {V D : Type*} [DecidableEq V] [DecidableEq D]
    (U : Finset V) (P : Finset D) (N : D → Finset V) (r : ℕ) (hr : 0 < r)
    (hN : ∀ i ∈ P, N i ⊆ U) (hd : ∀ i ∈ P, r ≤ (N i).card)
    (k : ℕ) (hk : P.card < 2^k) :
    ∃ S : Finset V, S.card ≤ (2*U.card/r + 1)*k ∧ ∀ i ∈ P, ∃ v ∈ S, v ∈ N i := by
  induction k generalizing P with
  | zero =>
    have hp : P = ∅ := card_eq_zero.mp (by rw [pow_zero] at hk;omega)
    exact ⟨∅,by simp,by simp [hp]⟩
  | succ k ih =>
    by_cases hP : P.Nonempty
    · obtain ⟨i,hi⟩ := hP
      have hu := (card_pos.mp (hr.trans_le (hd i hi))).mono (hN i hi)
      obtain ⟨A,Q,_,ha,hq,hhalf,hcov⟩ := exists_half_hitting_set U hu P N r hr hN hd
      have hrem : (P \ Q).card < 2^k := by
        rw [pow_succ] at hk
        have := card_sdiff_add_card_eq_card hq
        omega
      obtain ⟨B,hb,hcov'⟩ := ih _ (fun i h => hN i (mem_sdiff.mp h).1)
        (fun i h => hd i (mem_sdiff.mp h).1) hrem
      refine ⟨B ∪ A,(card_union_le _ _).trans (by rw [Nat.mul_succ];exact Nat.add_le_add hb ha),?_⟩
      intro i hi
      by_cases h : i ∈ Q
      · obtain ⟨v,hv,h'⟩ := hcov i h
        exact ⟨v,mem_union_right _ hv,h'⟩
      obtain ⟨v,hv,h'⟩ := hcov' i (mem_sdiff.mpr ⟨hi,h⟩)
      exact ⟨v,mem_union_left _ hv,h'⟩
    exact ⟨∅,by simp,by simp [not_nonempty_iff_eq_empty.mp hP]⟩

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
  {e d m a b : ℕ} {f : ℕ → V}

def rad (m e : ℕ) := m*m*e
def threshold (m e : ℕ) := (m*e)*rad m e
def toll (n d : ℕ) := (2*scale n + 8)*(4*d)
def fringe (n d : ℕ) := toll n d + 2*scale n

noncomputable def zone (A : Base G e d m) (P : Finset V) :=
  P ∪ area (meet A.B.clusters (area (near A.B.clusters A.S P)))

theorem light (A : Base G e (rad m e) m) (t : Track G A.H f a b)
    (hab : a ≤ b) (he : 0 < e) (hm : 0 < m)
    (hs : (zone A (seg f a b)).card < threshold m e) :
    A.K.edist (f a) (f b) ≤ ↑(b-a + toll (Fintype.card V) (rad m e)) := by
  let T := near A.B.clusters A.S (seg f a b)
  have h1 : (seg f a b).card < threshold m e :=
    (card_le_card (show seg f a b ⊆ zone A (seg f a b) from subset_union_left)).trans_lt hs
  rw [seg,card_image_of_injOn t.inj,Nat.card_Icc] at h1
  have h2 : T.card*m*e < threshold m e :=
    ((volume A.B A.good (show T ⊆ A.S from filter_subset _ _)).trans
      (card_le_card subset_union_right)).trans_lt hs
  have ht : T.card ≤ rad m e := by
    rw [threshold,mul_comm (m*e),← mul_assoc] at h2
    exact (Nat.lt_of_mul_lt_mul_right (Nat.lt_of_mul_lt_mul_right h2)).le
  have h3 := sections A.stop t hab (m*e) (by change b-a ≤ threshold m e;omega)
  have h4 := (distinct_exits A.good t).trans ht
  apply (route_cost A.B A.good t hab A.base A.strips A.mult).trans
  apply ENat.natCast_le_natCast.mpr
  apply Nat.add_le_add_left
  apply Nat.mul_le_mul_left
  have h5 : (m*e+1)*m ≤ 2*rad m e := by
    have h : 1 ≤ m*e := Nat.mul_pos hm he
    unfold rad
    nlinarith [Nat.mul_le_mul_right m h]
  change _ + T.card ≤ _
  omega

theorem zone_close (A : Base G e d m) {x : V} (hx : x ∈ zone A (seg f a b)) :
    ∃ i ∈ Icc a b, A.K.edist (f i) x ≤ ↑(d+4) := by
  rcases mem_union.mp hx with h|h
  · obtain ⟨i,hi,rfl⟩ := mem_image.mp h
    exact ⟨i,hi,by simp⟩
  obtain ⟨c,hc,hxc⟩ := mem_biUnion.mp h
  obtain ⟨hC,u,hu,hU⟩ := mm.mp hc
  obtain ⟨P,hP,hup⟩ := mem_biUnion.mp hU
  obtain ⟨hp,y,hy,hs⟩ := mem_filter.mp hP
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hs
  obtain ⟨v,hv,hiv⟩ := anchor A.B hy
  obtain ⟨hex,hdiam⟩ := A.good.exactOn P hp v hv u hup
  refine ⟨i,hi,(A.K.edist_triangle (v := v)).trans ?_⟩
  apply (add_le_add ((edist_anti A.base).trans hiv) ((A.K.edist_triangle (v := u)).trans
    (add_le_add ((edist_anti A.strips).trans (hex.trans hdiam))
      ((edist_anti A.base).trans (A.B.diameter c hC u hu x hxc))))).trans
  norm_cast
  omega

def Close (K : SimpleGraph V) (T : Finset V) (d : ℕ) (x : V) : Prop :=
  ∃ z ∈ T, K.edist x z ≤ ↑(d+4)

def Covered (K : SimpleGraph V) (T : Finset V) (d : ℕ) (f : ℕ → V) (l : ℕ) : Prop :=
  ∀ i j, i ≤ j → j ≤ l → (∀ k ∈ Icc i j, ¬Close K T d (f k)) →
    K.edist (f i) (f j) ≤ ↑(j-i + toll (Fintype.card V) d)

def rounds (n : ℕ) := 4 * scale (n+1)
def terminals (n m e : ℕ) := (2*n/threshold m e + 1)*rounds n

theorem select (A : Base G e (rad m e) m) (he : 0 < e) (hm : 0 < m) :
    ∃ T : Finset V, T.card ≤ terminals (Fintype.card V) m e ∧
      ∀ x y, G.Reachable x y → ∃ f : ℕ → V,
        f 0 = x ∧ f (G.dist x y) = y ∧ Track G A.H f 0 (G.dist x y) ∧
        Covered A.K T (rad m e) f (G.dist x y) := by
  let n := Fintype.card V
  have ex : ∀ x y, ∃ f : ℕ → V, G.Reachable x y →
      f 0 = x ∧ f (G.dist x y) = y ∧ Track G A.H f 0 (G.dist x y) := by
    intro x y
    by_cases hr : G.Reachable x y
    · obtain ⟨g,hg⟩ := track_exists A.good.sub hr
      exact ⟨g,fun _ => hg⟩
    exact ⟨fun _ => x,fun h => (hr h).elim⟩
  choose path hpath using ex
  let I := range (n+1)
  let D := (univ : Finset (V × V)) ×ˢ (I ×ˢ I)
  let N := fun p : (V × V) × (ℕ × ℕ) => zone A (seg (path p.1.1 p.1.2) p.2.1 p.2.2)
  let P := D.filter fun p => threshold m e ≤ (N p).card
  have hk : P.card < 2^rounds n := by
    apply (card_filter_le _ _).trans_lt
    have h : n+1 < 2^scale (n+1) := Nat.lt_pow_succ_log_self (by decide) _
    rw [rounds,mul_comm, pow_mul]
    simp only [D,I,card_product,card_univ,Fintype.card_prod,card_range]
    change n*n*((n+1)*(n+1)) < _
    exact lt_of_le_of_lt (show n*n*((n+1)*(n+1)) ≤ (n+1)^4 by
      rw [show (n+1)^4 = (n+1)*(n+1)*((n+1)*(n+1)) by ring]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.le_succ _) (Nat.le_succ _)))
      (Nat.pow_lt_pow_left h (by decide))
  have hr : 0 < threshold m e := by unfold threshold rad; positivity
  obtain ⟨T,ht,hcov⟩ := all_hits univ P N _ hr (fun _ _ => subset_univ _)
    (fun _ hi => (mem_filter.mp hi).2) _ hk
  rw [card_univ] at ht
  refine ⟨T,ht,?_⟩
  intro x y hxy
  obtain ⟨hx,hy,t⟩ := hpath x y hxy
  refine ⟨_,hx,hy,t,?_⟩
  intro i j hij hj hnone
  apply light A (t.sub (Nat.zero_le _) hj) hij he hm
  by_contra! bad
  have hn : G.dist x y ≤ n := by
    have hc := card_le_univ (seg (path x y) 0 (G.dist x y))
    rw [seg,card_image_of_injOn t.inj,Nat.card_Icc] at hc
    unfold n;omega
  have hmem : ((x,y),(i,j)) ∈ P := mem_filter.mpr ⟨mem_product.mpr
    ⟨mem_univ _,mem_product.mpr ⟨mem_range.mpr (by dsimp;omega),mem_range.mpr (by dsimp;omega)⟩⟩,bad⟩
  obtain ⟨z,hz,hz'⟩ := hcov _ hmem
  obtain ⟨k,hk',hkz⟩ := zone_close (f := path x y) (a := i) (b := j) A hz'
  exact hnone k hk' ⟨z,hz,hkz⟩
end SparseV1
