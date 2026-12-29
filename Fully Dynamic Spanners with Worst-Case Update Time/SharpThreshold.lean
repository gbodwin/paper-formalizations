import SharpClaims
import Mathlib.Data.Fintype.Prod
namespace DynamicSpanners.Sharp
open Finset
abbrev Grid (q : ℕ) := Fin q ×ₗ Fin q
instance gridFinite (q : ℕ) : Fintype (Grid q) := Fintype.ofEquiv (Fin q × Fin q) toLex

theorem grid_card (q : ℕ) : Fintype.card (Grid q) = q^2 := by
  rw [← Fintype.card_congr (toLex : Fin q × Fin q ≃ Grid q),
    Fintype.card_prod,Fintype.card_fin,Nat.pow_two]

/-- q disjoint cliques of order q, oriented by the second label. -/
def blocks (q : ℕ) : Graph (Grid q) := univ.filter fun e =>
  (ofLex e.1).1 = (ofLex e.2).1 ∧ (ofLex e.1).2 < (ofLex e.2).2

theorem blocks_simple (q : ℕ) : Simple (blocks q) := by
  intro u v a b
  exact lt_asymm (mem_filter.mp a).2.2 (mem_filter.mp b).2.2

theorem row_bound {q : ℕ} (u : Grid q) : (nbr (blocks q) u).card ≤ q - 1 := by
  let f := fun j : Fin q => toLex ((ofLex u).1,j)
  have mem : u ∈ univ.image f := mem_image.mpr ⟨(ofLex u).2,mem_univ _,rfl⟩
  have sub : nbr (blocks q) u ⊆ (univ.image f).erase u := by
    intro v a
    obtain ⟨eq,ne⟩ : (ofLex u).1 = (ofLex v).1 ∧ v ≠ u := by
      rcases mem_nbr.mp a with b|b
      · obtain ⟨h,k⟩ := (mem_filter.mp b).2
        exact ⟨h,by rintro rfl; exact (lt_irrefl _ k)⟩
      · obtain ⟨h,k⟩ := (mem_filter.mp b).2
        exact ⟨h.symm,by rintro rfl; exact (lt_irrefl _ k)⟩
    exact mem_erase.mpr ⟨ne,mem_image.mpr ⟨(ofLex v).2,mem_univ _,by unfold f; rw [eq]; rfl⟩⟩
  apply (card_le_card sub).trans
  rw [card_erase_of_mem mem]
  exact Nat.sub_le_sub_right (card_image_le.trans (by rw [card_univ,Fintype.card_fin])) _

theorem compulsory {q d : ℕ} (large : 2 ≤ q) (wide : q ≤ d+1)
    {H : Graph (Grid q)} (keep : Sub (B d (blocks q)) H) : q^3 ≤ 4*H.card := by
  let f := fun e : Grid q × Grid q => (e.1,(ofLex e.2).2)
  let diag := fun u : Grid q => (u,(ofLex u).2)
  have sub : (univ : Finset (Grid q × Fin q)) ⊆
      (H ∪ H.image Prod.swap).image f ∪ univ.image diag := by
    rintro ⟨u,j⟩ _
    by_cases eq : (ofLex u).2 = j
    · exact mem_union.mpr (.inr (mem_image.mpr ⟨u,mem_univ _,by unfold diag; rw [eq]⟩))
    let v : Grid q := toLex ((ofLex u).1,j)
    have edge : (u,v) ∈ B d (blocks q) := by
      apply mem_rows.mpr
      rw [first_all ((row_bound u).trans (show q-1 ≤ d by omega))]
      apply mem_nbr.mpr
      rcases lt_or_gt_of_ne eq with a|a
      · exact .inl (mem_filter.mpr ⟨mem_univ _,rfl,a⟩)
      · exact .inr (mem_filter.mpr ⟨mem_univ _,rfl,a⟩)
    refine mem_union.mpr (.inl (mem_image.mpr ⟨(u,v),?_,rfl⟩))
    rcases keep (Or.inl edge) with h|h
    · exact mem_union.mpr (.inl h)
    · exact mem_union.mpr (.inr (mem_image.mpr ⟨_,h,rfl⟩))
  have h := (card_le_card sub).trans ((card_union_le ..).trans
    (Nat.add_le_add (card_image_le.trans ((card_union_le ..).trans
      (Nat.add_le_add (Nat.le_refl _) card_image_le))) card_image_le))
  rw [card_univ,Fintype.card_prod,grid_card,Fintype.card_fin,card_univ,grid_card] at h
  have z := Nat.mul_le_mul_left (q^2) large
  rw [show q^3=q^2*q by ring]
  omega

def root (l : ℕ) := 2^(L l / 2)

theorem square {l : ℕ} (big : 128 ≤ l) : root l^2 = order l := by
  unfold root order
  rw [← Nat.pow_mul]
  have a : L l = 2*2^(l-1) := by
    unfold L
    exact (congrArg (fun i : ℕ => 2^i) (show l=l-1+1 by omega)).trans Nat.pow_succ'
  rw [a]; congr 1; omega

theorem plenty {l C : ℕ} (big : 128 ≤ l) (c : C ≤ L l) :
    64*C^3*L l^2 < root l ∧ 2 ≤ root l := by
  have h := (slack big).2
  constructor
  · apply (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 64 (Nat.pow_le_pow_left c 3))).trans_lt
    rw [show (64:ℕ)=2^6 by decide,show L l=2^l from rfl,
      ← Nat.pow_mul,← Nat.pow_mul,← Nat.pow_add,← Nat.pow_add]
    exact Nat.pow_lt_pow_right (by decide) (show 6+l*3+l*2 < L l/2 by omega)
  · exact Nat.le_self_pow (by omega : L l/2 ≠ 0) _

/-- Even allowing either adjacent rounding, the threshold in the sentence
before Corollary 3.7 can force the residual alone above the announced size. -/
theorem failure37 {l C d : ℕ} (big : 128 ≤ l) (c : C ≤ L l)
    (roundedUp : (order l*L l)^2 ≤ (d+1)^3) :
    let q := root l
    let G := blocks q
    Fintype.card (Grid q) = order l ∧ Simple G ∧ (insertions G).Nodup ∧
    (insertions G).toFinset = G ∧ (insertions G).length ≤ 4*(order l)^2 ∧
    ∀ H : Graph (Grid q), Sub (B d G) H → C^3*order l^4*L l^2 < H.card^3 := by
  intro q G
  have eq : q^2=order l := square big
  have n := (grid_card q).trans eq
  obtain ⟨a,b⟩ := plenty big c
  refine ⟨n,blocks_simple _,(inserted G).1,(inserted G).2.1,?_,?_⟩
  · rw [(inserted G).2.2]
    apply (card_le_card (subset_univ _)).trans
    rw [card_univ,Fintype.card_prod,n,← Nat.pow_two]; omega
  intro H keep
  have wide : q ≤ d+1 := by
    have cmp : q^3 ≤ (d+1)^3 := by
      apply le_trans _ roundedUp
      rw [←eq,Nat.mul_pow,← Nat.pow_mul]
      exact (Nat.pow_le_pow_right (by unfold q; omega : 0 < q) (by decide : 3 ≤ 2*2)).trans
        (Nat.le_mul_of_pos_right _ (Nat.pow_pos (show 0 < L l from Nat.pow_pos (by decide))))
    exact Nat.le_of_not_gt fun bad => Nat.not_lt_of_ge cmp (Nat.pow_lt_pow_left bad (by decide))
  have h := Nat.pow_le_pow_left (compulsory b wide keep) 3
  apply Nat.lt_of_mul_lt_mul_left (a:=64)
  calc
    _ = 64*C^3*L l^2*q^8 := by rw [←eq]; ring
    _ < q*q^8 := Nat.mul_lt_mul_of_pos_right a (Nat.pow_pos (show 0 < q by unfold q; omega))
    _ = (q^3)^3 := by ring
    _ ≤ (4*H.card)^3 := h
    _ = _ := by ring

end DynamicSpanners.Sharp
