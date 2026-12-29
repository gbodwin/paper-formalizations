import PathDiscrepancy.Raw
import PathDiscrepancy.Deletion
import PathDiscrepancy.DeletingRate

/-! Appendix B. The ordinary bound uses every remaining vertex as a
column. The new size is unbounded, even when the witness deletes most
original vertices. The remaining graph has its own all-pairs table. -/
namespace PathDiscrepancy.Shortcuts
open Finset Ordered
universe u
variable {R : Type u} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

theorem appendix_b (trace : LarsenTrace.{0,0}) (input : Grid.Sampling R) (m : ℕ) :
    ∃ (V : Type u) (f : Fintype V) (d : DecidableEq V) (b : ℕ),
      letI := f
      letI := d
      m ≤ Fintype.card V ∧ 1 ≤ b ∧ 2^b ≤ Fintype.card V ∧
      Ordinary R V (Fintype.card V) (2^78*b^2) := by
  let k := 320 + 16*m
  obtain ⟨C,K,G,l,g,lo,_,log,⟨w,T,p,s,h,hard⟩,_⟩ := Grid.raw_family trace input (2^k)
  have system : System (baseAdj G l) w T :=
    ⟨fun _ _ e => Or.symm e,s,p,h⟩
  obtain ⟨Y,a,d,Q,sys,simple,bad⟩ := ordinary system ((Nat.two_pow_pos k).trans_le lo) hard
  let j := max k g
  have big : 320 ≤ j := by unfold j k; omega
  have gj : g ≤ j := le_max_right _ _
  have exp : 2^(j-1) ≤ K.card := by
    rcases le_total k g with r|r
    · simpa only [j,max_eq_right r] using log
    exact (Nat.pow_le_pow_right (by decide : 0 < 2) (show j-1 ≤ k by unfold j; omega)).trans lo
  obtain ⟨x,y,test⟩ := bad (fun _ => true)
  have size : 2^(j/16) ≤ Fintype.card Y := by
    apply size_scale big exp
    exact test.trans (Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left gj 2))
      (Nat.pow_le_pow_left (answer_bound _ _) 4))
  have sm : Fintype.card Y ≤ K.card := by
    rw [Fintype.card_coe]
    simpa using card_le_univ Y
  have start : m ≤ j/16 := by unfold j k; omega
  refine ⟨Y,inferInstance,inferInstance,j/16,start.trans ((Nat.lt_two_pow_self).le.trans size),
    by omega,size,a,d,Q,sys,simple,fun c => ?_⟩
  obtain ⟨u,v,lb⟩ := bad c
  exact ⟨u,v,rate big gj sm lb⟩

end PathDiscrepancy.Shortcuts
