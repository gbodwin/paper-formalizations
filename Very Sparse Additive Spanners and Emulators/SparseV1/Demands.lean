import SparseV1.Printed
namespace SparseV1.Original
open Finset SimpleGraph SlackSparsification
attribute [local instance] Classical.propDecidable
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
  {C R S : Family V} {e m d l : ℕ} {f : ℕ → V}

def fires (C S : Family V) (d : ℕ) (P : Finset V) :=
  d ≤ 2*(meet S P).card ∨ d ≤ (meet (clean C S) P).card

noncomputable def demand (G : SimpleGraph V) (S : Family V) (d : ℕ) (P : Finset V) :=
  if d ≤ 2*(meet S P).card then univ.filter fun u =>
    ∃ x ∈ area (meet S P), G.edist u x ≤ 2 else P

/-- This works at every crossing, including overshoots. -/
theorem demand_size (B : Clustering G e C) (he : 0 < e) (hm : 0 < m)
    (cat : Catalogue G R (rad m e)) (hist : History R C m S) (stop : Stopped R C S m)
    (t : Path G f 0 l) (hav : Available R f 0 l (rad m e)) (conv : Interval S f 0 l)
    (tr : fires C S (rad m e) (seg f 0 l)) :
    threshold m e < 32 * (demand G S (rad m e) (seg f 0 l)).card := by
  let P := seg f 0 l
  let T := meet S P
  have pos : 0 < threshold m e := by unfold threshold rad;positivity
  unfold demand
  split
  next h =>
    let Q := univ.filter fun u => ∃ x ∈ area T, G.edist u x ≤ 2
    have sub : area (meet C (area T)) ⊆ Q := by
      intro v hv
      obtain ⟨c,hc,hx⟩ := mem_biUnion.mp hv
      obtain ⟨hc,y,hy,hy'⟩ := mm.mp hc
      exact mem_filter.mpr ⟨mem_univ _,y,hy',B.diam hc hx hy⟩
    have hit := (packing B cat hist (T:=T) (filter_subset _ _)).trans (card_le_card sub)
    have h1 : threshold m e ≤ 2*Q.card := by
      change rad m e ≤ 2*T.card at h
      unfold threshold
      apply (Nat.mul_le_mul_left _ h).trans
      rw [show m*e*(2*T.card)=2*(T.card*m*e) by ring]
      exact Nat.mul_le_mul_left 2 hit
    change _ < 32*Q.card
    omega
  next h =>
    have k := tr.resolve_left h
    rw [seg,card_image_of_injOn t.inj,Nat.card_Icc]
    by_cases hd : 4*m ≤ rad m e
    · have few : 2*(meet S (seg f 0 l)).card < (meet (clean C S) (seg f 0 l)).card := by omega
      have hh := (Nat.mul_le_mul_right (rad m e) k).trans
        (lemma_three stop hm B.apart hav (Nat.zero_le _) conv (hd.trans k) few)
      rw [Nat.sub_zero,show rad m e * rad m e = threshold m e * m by unfold threshold rad;ring] at hh
      have := Nat.le_of_mul_le_mul_right hh hm
      omega
    have hme : m*e < 4 := by
      unfold rad at hd
      rw [mul_assoc,mul_comm 4] at hd
      exact Nat.lt_of_mul_lt_mul_left (not_le.mp hd)
    have hm' := Nat.le_mul_of_pos_right m he
    have hd' : rad m e = m*(m*e) := by unfold rad;ring
    have hl : threshold m e ≤ 3*(3*3) := by
      rw [threshold,hd']; exact Nat.mul_le_mul (by omega) (Nat.mul_le_mul (by omega) (by omega))
    omega

def firstIndex (A : Finset ℕ) := if h : A.Nonempty then A.min' h else 0

noncomputable def requests (G : SimpleGraph V) (C S : Family V) (d : ℕ)
    (p : V → V → ℕ → V) : Family V :=
  let A := fun x y => (Icc 0 (G.dist x y)).filter fun i => fires C S d (seg (p x y) 0 i)
  let D := (univ : Finset (V × V)).filter fun z =>
    G.Reachable z.1 z.2 ∧ fires C S d (seg (p z.1 z.2) 0 (G.dist z.1 z.2))
  D.image fun z => demand G S d (seg (p z.1 z.2) 0
    (firstIndex (A z.1 z.2)))

theorem query_bounds (B : Clustering G e C) (he : 0 < e) (hm : 0 < m)
    (cat : Catalogue G R (rad m e)) (hist : History R C m S) (stop : Stopped R C S m)
    (p : V → V → ℕ → V)
    (paths : ∀ x y, G.Reachable x y → Path G (p x y) 0 (G.dist x y) ∧
      Available R (p x y) 0 (G.dist x y) (rad m e) ∧ Interval R (p x y) 0 (G.dist x y)) :
    let Q := requests G C S (rad m e) p
    Q.card ≤ Fintype.card V ^ 2 ∧ ∀ q ∈ Q, threshold m e < 32*q.card := by
  intro Q
  constructor
  · unfold Q requests
    apply card_image_le.trans
    apply (card_filter_le _ _).trans
    simp [sq]
  intro q hq
  obtain ⟨⟨x,y⟩,h,rfl⟩ := mem_image.mp hq
  obtain ⟨hr,hfire⟩ := (mem_filter.mp h).2
  obtain ⟨t,ha,hi⟩ := paths x y hr
  let A := (Icc 0 (G.dist x y)).filter fun i => fires C S (rad m e) (seg (p x y) 0 i)
  have hn : A.Nonempty := ⟨_,mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.zero_le _,le_rfl⟩,hfire⟩⟩
  have hl := mem_filter.mp (A.min'_mem hn)
  have hsub := (mem_Icc.mp hl.1).2
  change threshold m e < 32 * (demand G S (rad m e) (seg (p x y) 0 (firstIndex A))).card
  rw [firstIndex,dite_eq_left hn]
  apply demand_size B he hm cat hist stop (t.sub le_rfl hsub) _ _ hl.2
  · exact fun i j hu hij hj => ha i j hu hij (hj.trans hsub)
  exact fun P hp i hi' j hj => hi P (hist.subset hp) i (Icc_subset_Icc le_rfl hsub hi')
    j (Icc_subset_Icc le_rfl hsub hj)
