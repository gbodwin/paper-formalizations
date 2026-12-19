import DirectedFlowCutGap.CompactPrefixLaw

/-! A bound in terms of the actual stopping time. Each retry is charged
once. A successful output needs to fit only at a leaf with empty suffix. -/
namespace DirectedFlowCutGap.CompactPrefixCost
open BinaryArithmetic (Bits value predecessor predecessor_spec isZero isZero_spec value_lt)
open FiniteDrawTrees (Within)
open LazyFairBitTrees (Binary)
open CompactCanonicalOutput (Fits)
open CompactPrefixLoop (loop Probe extend_spec)
open CompactPrefixLaw (Agrees step)
open CompactFairWord (coin)
open CompactFreshBits (Report)

def First (probe : Probe) (r : Report) : Prop :=
  r.frame = (probe r.tape).1 ∧ r.frame ≠ none ∧
    ∀ m < r.tape.length, (probe (r.tape.take m)).1 = none

def rate (P W N : ℕ) := P + 64*(W+1) + 4*N + 32

theorem cost {A : Type} (probe : Probe) (encode : A → Bits → Bits)
    (tree : FiniteDrawTrees.Tree A) (binary : Binary tree)
    {P W N B : ℕ} (fee : ∀ t : Bits, t.length ≤ N → Fits (probe t).1 B → (probe t).2 ≤ P)
    (short : ∀ a, (encode a []).length ≤ B)
    (fuel seen : Bits) (spent depth : ℕ) (wide : fuel.length ≤ W)
    (small : seen.length + depth ≤ N) (enough : depth ≤ value fuel)
    (within : Within depth tree) (agree : Agrees probe encode seen tree)
    (r : Report) (mem : r ∈ (loop coin probe fuel seen spent).support) :
    (∃ tail, r.tape = seen ++ tail) ∧ r.tape.length ≤ seen.length + depth ∧
    r.frame = (probe r.tape).1 ∧ r.frame ≠ none ∧
    (∀ m, seen.length ≤ m → m < r.tape.length → (probe (r.tape.take m)).1 = none) ∧
    r.work ≤ spent + (r.tape.length - seen.length + 1)*rate P W N := by
  induction binary generalizing seen fuel spent depth with
  | pure a =>
    have h : (probe seen).1 = some (encode a []) := by
      simpa only [List.append_nil] using (show (probe (seen ++ [])).1 = some (encode a [])
        from agree [])
    have paid := fee seen (by omega) (by
      intro t eq
      rw [h,Option.some.injEq] at eq
      exact eq ▸ short a)
    rw [loop] at mem
    simp only [h] at mem
    change r ∈ (PMF.pure _).support at mem
    rw [PMF.support_pure,Set.mem_singleton_iff] at mem
    subst r
    refine ⟨⟨[],(List.append_nil _).symm⟩,Nat.le_add_right ..,h.symm,by simp,
      fun _ lo hi => False.elim (Nat.not_lt_of_ge lo hi),?_⟩
    simp only [Nat.sub_self,Nat.zero_add,Nat.one_mul,rate]
    omega
  | @draw next _ ih =>
    have h : (probe seen).1 = none := by
      simpa only [List.append_nil] using (show (probe (seen ++ [])).1 = none from agree [])
    have paid := fee seen (by omega) (by rw [h]; simp [Fits])
    have inv {n : ℕ} (bound : Within n (.draw 2 (by decide) next)) :
        0 < n ∧ ∀ i, Within (n-1) (next i) := by
      cases bound with
      | draw children => exact ⟨Nat.succ_pos _,children⟩
    obtain ⟨pos,children⟩ := inv within
    have nz : (isZero fuel).1 ≠ true := fun zero =>
      (Nat.ne_of_gt (pos.trans_le enough)) ((isZero_spec fuel).1.mp zero)
    rw [loop] at mem
    simp only [h,dite_eq_right nz] at mem
    change r ∈ (PMF.bind coin _).support at mem
    rw [coin,PMF.bind_map,PMF.mem_support_bind_iff] at mem
    obtain ⟨i,_,mem⟩ := mem
    let b := decide (i.val = 1)
    have ok : Agrees probe encode (seen ++ [b]) (next i) := by
      intro tail
      rw [List.append_assoc,List.singleton_append,agree _]
      exact congrArg (fun o => o.map (fun pair => encode pair.1 pair.2)) (step next i tail)
    simp only [Function.comp_apply,(extend_spec _ seen).1] at mem
    have pw : (predecessor fuel).1.length ≤ W := by
      rw [(predecessor_spec fuel).2.1]
      exact (Nat.size_le_size (Nat.sub_le _ _)).trans ((Nat.size_le.mpr (value_lt fuel)).trans wide)
    have size : (seen ++ [b]).length = seen.length + 1 := by simp
    obtain ⟨⟨tail,he⟩,len,out,success,minimal,total⟩ :=
      ih i _ (seen ++ [b]) _ _ pw (by rw [size]; omega)
        (by rw [(predecessor_spec fuel).1]; omega) (children i) ok mem
    rw [size] at len minimal total
    have prefEq : r.tape = seen ++ (b :: tail) := by rw [he,List.append_assoc,List.singleton_append]
    refine ⟨⟨_,prefEq⟩,by omega,out,success,?_,?_⟩
    · intro m lo hi
      rcases lo.eq_or_lt with eq | lt
      · rw [← eq,prefEq,List.take_left]
        exact h
      exact minimal m lt hi
    · have lower : seen.length < r.tape.length := by rw [prefEq,List.length_append,List.length_cons]; omega
      have hz := (isZero_spec fuel).2
      have hp := (predecessor_spec fuel).2.2
      have delta : r.tape.length - seen.length = r.tape.length - (seen.length+1) + 1 := by omega
      rw [delta,Nat.succ_mul]
      apply total.trans
      rw [(extend_spec _ seen).2]
      have add : (probe seen).2 + (isZero fuel).2 + (predecessor fuel).2 +
          (4*seen.length+3) + 16 ≤ rate P W N := by unfold rate; omega
      omega

end DirectedFlowCutGap.CompactPrefixCost
