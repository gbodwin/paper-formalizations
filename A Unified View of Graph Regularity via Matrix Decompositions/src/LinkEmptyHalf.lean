import LinkEmptyTest
namespace GraphRegularity.Gate.Trial.Handoff
open Machine Addr Cost
variable {n r w j k κ U : ℕ} {τ ε : ℚ} {A : MatrixQ n} {g : Fin n → Fin n → Bool}
namespace Empty
def side (n : ℕ) := ((Key.vs n).take (n/2)).toFinset
theorem half (n : ℕ) : (side n).card=n/2 ∧ Gate.mask (Key.vs n) (side n)=
    List.replicate (n/2) true ++ List.replicate (n-n/2) false := by
  let a := (Key.vs n).take (n/2)
  let b := (Key.vs n).drop (n/2)
  have e : a++b=Key.vs n := List.take_append_drop _ _
  have h : (a++b).Nodup := e.symm ▸ (show (Key.vs n).Nodup from List.nodup_finRange _)
  have u : a.length=n/2 := by simp [a,Key.vs,Nat.div_le_self]
  have v : b.length=n-n/2 := by simp [b,Key.vs]
  have x : a.map (Gate.mark (side n))=List.replicate a.length true :=
    List.map_eq_replicate_iff.mpr (fun i hi => decide_eq_true (List.mem_toFinset.mpr hi))
  have y : b.map (Gate.mark (side n))=List.replicate b.length false :=
    List.map_eq_replicate_iff.mpr (fun i hi => decide_eq_false (fun z => h.disjoint (List.mem_toFinset.mp z) hi))
  exact ⟨(List.toFinset_card_of_nodup h.of_append_left).trans u,by
    rw [Gate.mask,←e,List.map_append,x,y,u,v]⟩
inductive Split where
  | read (n k : ℕ) (s : Tape)
  | add (k : ℕ) (s : Tape)
def divide : Box ℕ Tape where
  S := Split
  start n := .read n 0 []
  step
    | .read (n+2) k s => some (.read n (k+1) (false::s))
    | .read 1 k s => some (.add k (false::s))
    | .read 0 k s => some (.add k s)
    | .add (k+1) s => some (.add k (true::s))
    | _ => none
  out
    | .add 0 s => some s
    | _ => none
theorem collect (n k : ℕ) (t : Tape) :
    Within divide.step (n/2+1) (Split.read n k t)
      (.add (k+n/2) (List.replicate (n-n/2) false++t)) := by
  match n with
  | 0 | 1 => exact .one rfl
  | n+2 =>
    have h := collect n (k+1) (false::t)
    rw [Nat.add_div_right _ (by decide : 0 < 2),show k+(n/2+1)=k+1+n/2 by omega,
      show n+2-(n/2+1)=n-n/2+1 by omega,List.replicate_succ']
    rw [List.append_assoc,List.singleton_append]
    exact .cons rfl h
theorem divideT (n : ℕ) : divide.Runs (n+1) n (Gate.mask (Key.vs n) (side n)) := by
  have f (k : ℕ) (s : Tape) : Within divide.step k (Split.add k s)
      (.add 0 (List.replicate k true++s)) := by
    induction k generalizing s with
    | zero => exact .exactT (.refl _)
    | succ k ih =>
      rw [List.replicate_succ',List.append_assoc,List.singleton_append]
      exact .cons rfl (ih _)
  have a := collect n 0 []
  rw [zero_add,List.append_nil] at a
  rw [(half n).2]
  exact ⟨_,(a.trans (f _ _)).mono (by omega),rfl,rfl⟩
end Empty
end GraphRegularity.Gate.Trial.Handoff
