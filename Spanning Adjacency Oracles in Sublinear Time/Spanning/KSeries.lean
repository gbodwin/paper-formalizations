import Spanning.KError

namespace Spanning.CertRead
open Memory Sampling Sampling.Machine Memory.Register Memory.Bounds State Finset
variable {n L R R₀ k t : ℕ} {I : Input n} {o : Order n}
  {ds : List (RAM.Local n)} {ss : List (State (Vertex n))} {D : Type}

def setupFee (n L : ℕ) := 15*n+12 + (2*n*(12*L+19)+2)+8
def perStage (n L Q j : ℕ) := (2*L+1)*n*(3*Q*j)

def construct (I : Input n) (o : Order n) (L R j : ℕ) :
    ℕ → ℕ → List (RAM.Local n) → Op L (List (RAM.Local n))
| 0, _, ds => .pay 4 (.finish ds)
| k+1, t, ds =>
  .pay (setupFee n L)
    (pass I o ds L ((t+1)*R) j (fun d => construct I o L R j k (t+1) (d::ds))
      (n+L) (beginStage I o L))

theorem initial_credit (n L : ℕ) : credits L (State.initial (V := Vertex n)) ≤ (2*L+1)*n := by
  simp only [credits,State.initial,Nat.sub_zero]
  have low : ((State.start : State (Vertex n)).low 0).card ≤ n := by
    simpa [Vertex] using card_le_univ ((State.start : State (Vertex n)).low 0)
  exact (Nat.add_le_add le_rfl low).trans_eq (by simp only [Vertex,Fintype.card_fin];ring)

theorem series_loss (h : Limits n L R₀) (old : Linked n ds ss)
    (I : Input n) (o : Order n) (R j k t K : ℕ) (many : t+k ≤ K)
    (rp : 0 < R) (jp : 0 < j)
    (P : List (RAM.Local n) → Prop) [DecidablePred P] (U : D → Prop) [DecidablePred U]
    (post : List (RunState (Vertex n)) → Dice D)
    (finish : ∀ ds' (zs : List (RunState (Vertex n))),
      Linked n ds' (zs.reverse.map RunState.cur ++ ss) →
      (Op.finish (L := L) ds').loss P ≤ Dice.prob U (post zs)) :
    (construct I o L R j k t ds).loss P ≤
      Dice.prob U (cascade I.graph L R j k t (remaining I.graph ss) post) +
        ((k*perStage n L (K*R) j : ℕ) : ℚ)*err n := by
  induction k generalizing ds ss t post with
  | zero =>
    simp only [construct,Op.loss,cascade,zero_mul,Nat.cast_zero,add_zero]
    exact finish _ [] old
  | succ k ih =>
    rw [construct,Op.loss,cascade,show Fintype.card (Vertex n) = n from Fintype.card_fin _,
      Nat.succ_mul k,Nat.cast_add,add_mul _ _ (err n)]
    refine pass_loss h old _ _ (Nat.mul_pos (Nat.succ_pos _) rp) jp _ _ P U _ ?finish
      (start_rel h I o) ?room
    case room =>
      apply Nat.mul_le_mul (initial_credit n L)
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by omega)))
    case finish =>
      intro d z link
      rw [← remaining_cons]
      apply ih link _ (by omega)
      intro ds' zs done
      apply finish
      simpa only [List.reverse_cons,List.map_append,List.map_cons,List.map_nil,
        List.append_assoc,List.cons_append,List.nil_append] using done

end Spanning.CertRead
