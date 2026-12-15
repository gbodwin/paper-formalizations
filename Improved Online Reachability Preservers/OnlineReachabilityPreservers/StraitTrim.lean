import OnlineReachabilityPreservers.SeparatorGrowth

/-! Fitting two independent supports into one label budget.
The two parts can use different copies of the same label. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Comparison.Separator
open Finset

variable {α β : Type} [DecidableEq β] {S T : Finset α} {f : α → β} {M n r : ℕ}

private theorem full_fibers {c : ℕ}
    (large : ∀ b ∈ S.image f, c < (S.filter fun x => f x = b).card) :
    (S.image f).card * (c+1) ≤ S.card := by
  have hit : Set.MapsTo f ↑S ↑(S.image f) := fun _ h => mem_image_of_mem f h
  calc
    _ = ∑ _b ∈ S.image f, (c+1) := by simp
    _ ≤ ∑ b ∈ S.image f, (S.filter fun x => f x = b).card :=
      sum_le_sum fun b hb => large b hb
    _ = _ := (card_eq_sum_card_fiberwise hit).symm

private theorem shrink {c : ℕ} (b : β) (hb : b ∈ S.image f)
    (low : (S.filter fun x => f x = b).card ≤ c) :
    ∃ A ⊆ S, (A.image f).card < (S.image f).card ∧ S.card ≤ A.card + c := by
  let A := S.filter fun x => ¬ f x = b
  have sub : A.image f ⊆ (S.image f).erase b := by
    intro a h
    obtain ⟨x,hx,rfl⟩ := mem_image.mp h
    exact mem_erase.mpr ⟨(mem_filter.mp hx).2,mem_image_of_mem _ (mem_filter.mp hx).1⟩
  have pos := card_pos.mpr (show (S.image f).Nonempty from ⟨b,hb⟩)
  have eq : (S.filter fun x => f x = b).card + A.card = S.card :=
    card_filter_add_card_filter_not _
  have le := card_le_card sub
  rw [card_erase_of_mem hb] at le
  exact ⟨A,filter_subset _ _,by omega,by omega⟩

theorem trim_pair (total : S.card + T.card ≤ M)
    (slots : (S.image f).card + (T.image f).card ≤ n+r) :
    ∃ A ⊆ S, ∃ B ⊆ T, (A.image f).card + (B.image f).card ≤ n ∧
      S.card + T.card ≤ A.card + B.card + r * (M/(n+1)) := by
  induction r generalizing S T with
  | zero => exact ⟨S,Subset.rfl,T,Subset.rfl,by omega,by simp⟩
  | succ r ih =>
    by_cases fit : (S.image f).card + (T.image f).card ≤ n
    · exact ⟨S,Subset.rfl,T,Subset.rfl,fit,by omega⟩
    simp only [Nat.succ_mul]
    by_cases left : ∃ b ∈ S.image f, (S.filter fun x => f x = b).card ≤ M/(n+1)
    · obtain ⟨b,hb,small⟩ := left
      obtain ⟨A,sub,drop,cost⟩ := shrink b hb small
      have le := card_le_card sub
      obtain ⟨X,hx,Y,hy,fits,pay⟩ := ih (S := A) (T := T) (by omega) (by omega)
      exact ⟨X,hx.trans sub,Y,hy,fits,by omega⟩
    by_cases right : ∃ b ∈ T.image f, (T.filter fun x => f x = b).card ≤ M/(n+1)
    · obtain ⟨b,hb,small⟩ := right
      obtain ⟨B,sub,drop,cost⟩ := shrink b hb small
      have le := card_le_card sub
      obtain ⟨X,hx,Y,hy,fits,pay⟩ := ih (S := S) (T := B) (by omega) (by omega)
      exact ⟨X,hx,Y,hy.trans sub,fits,by omega⟩
    push Not at left right
    have le := add_le_add (full_fibers left) (full_fibers right)
    rw [← Nat.add_mul] at le
    have bad := (Nat.mul_le_mul_right (M/(n+1)+1) (Nat.lt_of_not_ge fit)).trans (le.trans total)
    rw [Nat.mul_comm] at bad
    have := (Nat.le_div_iff_mul_le (Nat.succ_pos n)).mpr bad
    exact False.elim <| (Nat.not_succ_le_self (M/(n+1))) this

end OnlineReachabilityPreservers.Comparison.Separator
