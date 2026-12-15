import OnlineReachabilityPreservers.WillowBoundary

/-! Group equal scores in bounded consecutive batches within their score class. -/

set_option autoImplicit false
namespace OnlineReachabilityPreservers.Ash
open Finset Comparison HalfCrossing Crest Willow
open scoped Classical
local notation "Before" => SourceAudit.BeforeIn
variable {n p W : ℕ} {src rows : Family n p} {i : Fin p} {x y z w : Fin n}
variable {I : Type} [LinearOrder I] [Fintype I]

theorem convex_bins {s t : Finset I} (sub : t ⊆ s) {D : ℕ} (pos : 0 < D)
    (score : I → Fin (s.card / D + 1)) :
    ∃ tag : I → ℕ, (∀ i, tag i < 2 * (s.card / D) + 1) ∧
      (∀ k, (t.filter fun i => tag i = k).card ≤ D) ∧
      (∀ i j, tag i = tag j → score i = score j) ∧
      ∀ i j k, i ≤ j → j ≤ k → score i = score j → tag i = tag k → tag i = tag j := by
  let B := Fin (s.card / D + 1)
  let bins (b : B) := t.filter fun i => score i = b
  let rank (i : I) := (predecessors (bins (score i)) i).card / D
  let idx (i : I) : BlockIndex bins D := ⟨score i,rank i,by
    exact Nat.lt_succ_of_le (Nat.div_le_div_right (card_filter_le _ _))⟩
  let tag (i : I) := (Fintype.equivFin _ (idx i)).val
  have identify {i j} (eq : tag i = tag j) : idx i = idx j :=
    (Fintype.equivFin _).injective (Fin.ext eq)
  have same (i j) (eq : tag i = tag j) : score i = score j :=
    congrArg (fun k : BlockIndex bins D => k.fst) (identify eq)
  refine ⟨tag,?_,?_,same,?_⟩
  · have sum : ∑ b : B, (bins b).card = t.card :=
      (card_eq_sum_card_fiberwise (f := score) (t := univ) (fun _ _ => mem_univ _)).symm
    have div : (∑ b : B, (bins b).card / D) ≤ s.card / D := by
      apply (Nat.le_div_iff_mul_le pos).mpr
      rw [sum_mul]
      exact (sum_le_sum (fun b _ => Nat.div_mul_le_self (bins b).card D)).trans
        (sum.trans_le (card_le_card sub))
    intro i
    apply lt_of_lt_of_le (Fintype.equivFin _ (idx i)).isLt
    rw [Fintype.card_lex,Fintype.card_sigma]
    have count (b : B) : Fintype.card (Fin (blockCount (bins b) D)) = (bins b).card / D + 1 := Fintype.card_fin _
    simp only [count,sum_add_distrib,sum_const,card_univ,smul_eq_mul,mul_one]
    rw [show Fintype.card B = s.card / D + 1 from Fintype.card_fin _]
    omega
  · intro k
    by_cases found : ∃ i, tag i = k
    · obtain ⟨i,rfl⟩ := found
      refine (card_le_card ?_).trans (orderBlock_card (bins (score i)) pos (rank i))
      intro j hj
      obtain ⟨jt,eq⟩ := mem_filter.mp hj
      have key := same j i eq
      have r : rank j = rank i :=
        congrArg (fun z : BlockIndex bins D => z.snd.val) (identify eq)
      unfold rank at r
      rw [key] at r
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨jt,key⟩,r⟩
    · push Not at found
      simp [found]


  · intro i j k ij jk equal outer
    have keys := same i k outer
    have h : rank i = rank k := congrArg (fun z : BlockIndex bins D => z.snd.val) (identify outer)
    have mid : rank i = rank j := by
      unfold rank at *
      rw [← keys] at h
      rw [← equal]
      exact le_antisymm (Nat.div_le_div_right (predecessor_count_mono _ ij))
        ((Nat.div_le_div_right (predecessor_count_mono _ jk)).trans_eq h.symm)
    have ext (a b : BlockIndex bins D) (u : a.fst = b.fst) (v : a.snd.val = b.snd.val) : a = b := by
      rcases a with ⟨a,m⟩
      rcases b with ⟨b,l⟩
      change a = b at u
      subst b
      exact congrArg (fun q => (⟨a,q⟩ : BlockIndex bins D)) (Fin.ext v)
    have eq : idx i = idx j := ext _ _ equal mid
    exact congrArg (fun z => (Fintype.equivFin _ z).val) eq

end OnlineReachabilityPreservers.Ash
