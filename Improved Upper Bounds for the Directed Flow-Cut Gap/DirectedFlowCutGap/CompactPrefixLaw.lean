import DirectedFlowCutGap.CompactPrefixLoop

/-! Read exactly until a leaf. The decoded answer distribution is
the ideal tree distribution, with an empty suffix at the first success. -/
namespace DirectedFlowCutGap.CompactPrefixLaw
open BinaryArithmetic (Bits value predecessor predecessor_spec isZero isZero_spec)
open FiniteDrawTrees (Within ideal uniformDraw)
open LazyFairBitTrees (Binary)
open PairedCutSearch (observeTape)
open CompactPrefixLoop (loop Probe extend_spec)
open CompactFairWord (coin)
open CompactFreshBits (Report)

variable {A : Type}

theorem step (next : Fin 2 → FiniteDrawTrees.Tree A) (i : Fin 2) (t : Bits) :
    observeTape (.draw 2 (by decide) next) (decide (i.val = 1) :: t) =
      observeTape (next i) t := by
  have one := EncodedSolverBits.run_bind_observe
    (FiniteDrawTrees.Tree.draw 2 (by decide) FiniteDrawTrees.Tree.pure) next (decide (i.val = 1) :: t)
  exact one.trans (by fin_cases i <;> rfl)

def Agrees (probe : Probe) (encode : A → Bits → Bits) (seen : Bits) (tree : FiniteDrawTrees.Tree A) : Prop :=
  ∀ tail, (probe (seen ++ tail)).1 =
    (observeTape tree tail).map (fun pair => encode pair.1 pair.2)

theorem law (probe : Probe) (encode : A → Bits → Bits) (tree : FiniteDrawTrees.Tree A)
    (binary : Binary tree) (fuel seen : Bits) (spent : ℕ)
    (within : Within (value fuel) tree) (agree : Agrees probe encode seen tree) :
    (loop coin probe fuel seen spent).map Report.frame =
      (ideal tree).map (fun a => some (encode a [])) := by
  induction binary generalizing seen fuel spent with
  | pure a =>
    have h : (probe seen).1 = some (encode a []) := by
      simpa only [List.append_nil] using (show (probe (seen ++ [])).1 = some (encode a [])
        from agree [])
    rw [loop]
    simp only [h]
    exact PMF.pure_map _ _ |>.trans (PMF.pure_map (fun x => some (encode x [])) a).symm
  | @draw next _ ih =>
    have h : (probe seen).1 = none := by
      simpa only [List.append_nil] using (show (probe (seen ++ [])).1 = none from agree [])
    have inv {n : ℕ} (bound : Within n (.draw 2 (by decide) next)) :
        0 < n ∧ ∀ i, Within (n-1) (next i) := by
      cases bound with
      | draw children => exact ⟨Nat.succ_pos _,children⟩
    obtain ⟨pos,children⟩ := inv within
    have nz : (isZero fuel).1 ≠ true := fun zero =>
      (Nat.ne_of_gt pos) ((isZero_spec fuel).1.mp zero)
    rw [loop]
    simp only [h,dite_eq_right nz]
    change (PMF.bind coin _).map Report.frame =
      ((uniformDraw 2 (by decide)).bind fun i => ideal (next i)).map _
    rw [coin,PMF.bind_map,PMF.map_bind,PMF.map_bind]
    apply congrArg ((uniformDraw 2 (by decide)).bind)
    funext i
    have ok : Agrees probe encode (seen ++ [decide (i.val = 1)]) (next i) := by
      intro tail
      rw [List.append_assoc,List.singleton_append,agree _,step]
    simp only [Function.comp_apply,(extend_spec _ seen).1]
    exact ih i _ _ _ (by rw [(predecessor_spec fuel).1]; exact children i) ok

end DirectedFlowCutGap.CompactPrefixLaw
