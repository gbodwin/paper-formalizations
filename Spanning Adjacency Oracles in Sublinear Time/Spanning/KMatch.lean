import Spanning.KMask
import Spanning.KReady

namespace Spanning.CertRead
open Finset Sampling Sampling.Machine State Memory Memory.Register Memory.Bounds
variable {n L R b f : ℕ} {I : Input n} {C : Cells n L} {M : Machine n}
  {s : State (Vertex n)} {o : Order n} {H : RAM.Heap}

/-- A coupling tree. The two processes only need to agree at supported
draws. In particular unsupported continuations need no valid heap. -/
inductive Coupled {A B : Type} (r : A → B → Prop) : Dice A → Dice B → Prop
| done {a b} : r a b → Coupled r (.done a) (.done b)
| roll {T : Type} {E : Finset T} {h : E.Nonempty} {a : T → Dice A} {b : T → Dice B} :
    (∀ i ∈ E, Coupled r (a i) (b i)) → Coupled r (.roll E h a) (.roll E h b)

theorem Coupled.transfer {A B : Type} {r : A → B → Prop} {a : Dice A} {b : Dice B}
    (c : Coupled r a b) (P : A → Prop) (Q : B → Prop) [DecidablePred P] [DecidablePred Q]
    (imp : ∀ u v, r u v → P u → Q v) : Dice.prob P a ≤ Dice.prob Q b := by
  induction c with
  | @done u v h =>
    by_cases p : P u
    · simp [Dice.prob,p,imp u v h p]
    · simp only [Dice.prob,p,ite_false]
      split <;> norm_num
  | roll _ ih =>
    rw [Dice.prob,Dice.prob]
    exact div_le_div_of_nonneg_right (sum_le_sum ih) (Nat.cast_nonneg _)

/-- This set specifies the law of a single sample from the original
graph. It does not depend on any decoder for an earlier stage. -/
def sourcePool (I : Input n) (a : Live (Vertex n)) (b : ℕ) :=
  I.graph.filter fun e => isHere a b e.1 ∨ isHere a b e.2

theorem Built.pool_eq (z : Built I o b f C H M s) :
    sourcePool I (Register.view o.base C) b = State.pool I.graph s b := by
  have q := z.model
  obtain ⟨t,p,lab,ok,_⟩ := z.valid.data
  have eq (x : Vertex n) : isHere (Register.view o.base C) b x = true ↔ s.active b x := by
    simpa only [isHere,current,q.1,(q.2.1 _).2.2,lab] using ok.current_iff p b x
  ext e
  simp only [sourcePool,State.pool,mem_filter,eq]

theorem included {G : Graph (Vertex n)} {ss : List (State (Vertex n))}
    {e : Edge n} (ok : e ∈ successes (remaining G ss) s b) :
    e ∈ successes G s b := by
  obtain ⟨mem,t⟩ := mem_filter.mp ok
  exact mem_filter.mpr ⟨(mem_sdiff.mp mem).1,t⟩

end Spanning.CertRead
