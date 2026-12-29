import ReachabilityPreservers.Ballots
namespace ReachabilityPreservers.Rounding
open Finset Thin Search Density
variable {V : Type*} [LinearOrder V] [Fintype V] {G Q A : Graph V} {x : LP V} {d k B : ℕ}

def cuts (G Q : Graph V) (x : LP V) (d k : ℕ) :=
  (Q.filter fun p => (support x d p).card < k).biUnion fun p =>
    (support x d p).powerset.image (cut G (support x d p))

theorem cuts_size (G Q : Graph V) (x : LP V) (d k : ℕ) :
    (cuts G Q x d k).card ≤ Q.card*2^k := by
  unfold cuts
  apply card_biUnion_le.trans
  apply le_trans (b := ∑ _p ∈ Q.filter (fun p => (support x d p).card < k), 2^k)
  · apply sum_le_sum
    intro p h
    apply card_image_le.trans
    rw [card_powerset]
    exact Nat.pow_le_pow_right (by decide) (mem_filter.mp h).2.le
  rw [sum_const,Nat.nsmul_eq_mul]
  exact Nat.mul_le_mul_right _ (card_filter_le _ _)

def bad (Q : Graph V) (x : LP V) (d k : ℕ) (A : Graph V) :=
  ∃ p ∈ x.heavy Q, (support x d p).card < k ∧ p.2 ∉ fromNode A p.1

theorem missed (ok : x.Feasible G Q d) (fail : bad Q x d k A) (B : ℕ) :
    ∃ C ∈ cuts G Q x d k, B ≤ mass B x C ∧ Miss A C := by
  obtain ⟨p,h,l,t⟩ := fail
  obtain ⟨m,u⟩ := mem_filter.mp h
  let U := support x d p ∩ fromNode A p.1
  let C := cut G (support x d p) U
  refine ⟨C,mem_biUnion.mpr ⟨p,mem_filter.mpr ⟨m,l⟩,mem_image.mpr
      ⟨U,mem_powerset.mpr inter_subset_left,rfl⟩⟩,?_,?_⟩
  · have a := ok.flows p m
    have pos := ok.positive
    have s : p.1 ∈ U := by
      refine mem_inter.mpr ⟨mem_biUnion.mpr ⟨0,mem_range.mpr (by omega),mem_filter.mpr
        ⟨mem_univ _,?_⟩⟩,(from_spec _ _ _).mpr .refl⟩
      rw [a.start,point,ite_eq_left rfl]
      omega
    exact popular_cut pos (u.trans (Nat.mul_le_mul_left _ (cut_bound a U s
      (fun z => t (mem_inter.mp z).2))))
  intro e he b
  obtain ⟨_,v,w,y⟩ := mem_filter.mp b
  have r := (from_spec _ _ _).mp (mem_inter.mp v).2
  exact y (mem_inter.mpr ⟨w,(from_spec _ _ _).mpr (r.tail he)⟩)

open scoped Classical in
theorem tail_bound (ok : x.Feasible G Q d) (pos : 0 < B) (k r : ℕ) :
    let R := tapes B x G r
    2^r * (R.filter (fun y => bad Q x d k (draw y))).card ≤ Q.card * 2^k * R.card := by
  let R := tapes B x G r
  let F := (cuts G Q x d k).filter (fun C => B ≤ mass B x C)
  let X := fun C => R.filter (fun y => Miss (draw y) C)
  have sub : (R.filter fun y => bad Q x d k (draw y)) ⊆ F.biUnion X := by
    intro y hy
    obtain ⟨m,a⟩ := mem_filter.mp hy
    obtain ⟨C,h,l,u⟩ := missed ok a B
    exact mem_biUnion.mpr ⟨C,mem_filter.mpr ⟨h,l⟩,mem_filter.mpr ⟨m,u⟩⟩
  have h (C) (m : C ∈ F) : 2^r * (X C).card ≤ R.card := by
    obtain ⟨s,t⟩ := mem_filter.mp m
    obtain ⟨_,_,l⟩ := mem_biUnion.mp s
    obtain ⟨U,_,rfl⟩ := mem_image.mp l
    exact miss pos (filter_subset _ _) t _
  apply (Nat.mul_le_mul_left _ ((card_le_card sub).trans card_biUnion_le)).trans
  rw [mul_sum]
  apply (sum_le_sum h).trans
  rw [sum_const,Nat.nsmul_eq_mul]
  exact Nat.mul_le_mul_right _ ((card_filter_le _ _).trans (cuts_size _ _ _ _ _))

def repeats (n k c : ℕ) := k + (c+2)*bits n

theorem repeats_le {n : ℕ} (hk : 0 < k) (c : ℕ) :
    repeats n k c ≤ (c+3)*bits n*k := by
  have b : 1 ≤ bits n := Nat.succ_pos _
  have a : k ≤ bits n*k := Nat.le_mul_of_pos_left k b
  have u := Nat.le_mul_of_pos_right ((c+2)*bits n) hk
  rw [repeats,Nat.succ_mul (c+2),add_mul ((c+2)*bits n)]
  omega

open scoped Classical in
theorem chance [Nonempty V] (ok : x.Feasible G Q d) (pos : 0 < B) (k c : ℕ) :
    let n := Fintype.card V
    let R := tapes B x G (repeats n k c)
    n^c * (R.filter (fun y => bad Q x d k (draw y))).card ≤ R.card := by
  let n := Fintype.card V
  have h : n^c*(n^2*2^k) ≤ 2^repeats n k c := by
    rw [repeats,pow_add]
    calc
      _ = 2^k*(n^2*n^c) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (high_probability n c)
  apply Nat.le_of_mul_le_mul_left _ (show 0 < n^2*2^k by
    have : 0 < n := Fintype.card_pos
    positivity)
  rw [← mul_assoc,mul_comm _ (n^c)]
  exact (Nat.mul_le_mul_right _ h).trans ((tail_bound ok pos k _).trans
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Thin.cap Q))))
end ReachabilityPreservers.Rounding
