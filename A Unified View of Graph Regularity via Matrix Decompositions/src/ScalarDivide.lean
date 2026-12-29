import ScalarSum
namespace GraphRegularity.Gate.Divider
inductive State where
  | init (a b x r : Tape)
  | run (x q a b : Tape)
  | sub (x q a b : Tape) (c : Bool) (u v z : Tape)
  | back (x q : Tape) (take : Bool) (u v z a b : Tape)
  | done (q a b : Tape)
deriving Repr

def step : State → Option State
  | .init (i::a) b x r => some (.init a b (i::x) (false::r))
  | .init [] b x r => some (.run x [] r b)
  | .run (i::x) q a b => some (.sub x q (i::a) b false [] [] [])
  | .run [] q a b => some (.done q a b)
  | .sub x q (i::a) (j::b) c u v z =>
      some (.sub x q a b (Mag.borrow i j c) (i::u) (j::v) (sumBit i j c::z))
  | .sub x q (i::a) [] c u v z => some (.back x q (i || !c) u v z a [])
  | .back x q f (i::u) (j::v) (k::z) a b =>
      some (.back x q f u v z ((if f then k else i)::a) (j::b))
  | .back x q f [] [] [] a b => some (.run x (f::q) a b)
  | _ => none

theorem initT (a b x r : Tape) : Trace step (a.length+1) (.init a b x r)
    (.run (a.reverse ++ x) [] (List.replicate a.length false ++ r) b) := by
  induction a generalizing x r with
  | nil => exact .cons rfl (.refl _)
  | cons i a ih =>
    rw [List.length_cons,List.reverse_cons,List.append_assoc,List.singleton_append,
      List.replicate_succ',List.append_assoc,List.singleton_append]
    exact .cons rfl (ih _ _)

theorem backT (x q : Tape) (f : Bool) (u v z a b : Tape) (e : u.length = v.length)
    (h : z.length = v.length) :
    Trace step (v.length+1) (.back x q f u v z a b)
      (.run x (f::q) ((if f then z.reverse else u.reverse) ++ a) (v.reverse ++ b)) := by
  induction v generalizing u z a b with
  | nil =>
    simp at e h
    subst u z
    cases f <;> exact .cons rfl (.refl _)
  | cons j v ih =>
    cases u <;> cases z <;> simp at e h
    cases f <;> simp only [List.reverse_cons,List.append_assoc,List.singleton_append,
      Bool.false_eq_true,↓reduceIte] <;> exact .cons rfl (ih _ _ _ _ e h)

theorem subT (x q a b : Tape) (c : Bool) (u v z : Tape) (h : a.length = b.length+1) :
    ∃ (i d : Bool) (l r : Tape), l.length = b.length ∧ r.length = b.length ∧
      val a = val l + 2^b.length*i.toNat ∧
      val r + val b + c.toNat = val l + 2^b.length*d.toNat ∧
      Trace step (b.length+1) (.sub x q a b c u v z)
        (.back x q (i || !d) (l.reverse ++ u) (b.reverse ++ v) (r.reverse ++ z) [] []) := by
  induction b generalizing a c u v z with
  | nil =>
    obtain ⟨i,hi⟩ := List.length_eq_one_iff.mp h
    subst a
    exact ⟨i,c,[],[],rfl,rfl,by simp [val],by simp [val],.cons rfl (.refl _)⟩
  | cons j b ih =>
    cases a with
    | nil => simp at h
    | cons k a =>
      obtain ⟨i,d,l,r,hl,hr,p,s,t⟩ := ih a (Mag.borrow k j c) (k::u) (j::v)
        (sumBit k j c::z) (by simpa using h)
      refine ⟨i,d,k::l,sumBit k j c::r,by simp [hl],by simp [hr],?_,?_,?_⟩
      · rw [val,val,List.length_cons,pow_succ,mul_right_comm (2^b.length) 2 i.toNat]
        omega
      · rw [val,val,val,List.length_cons,pow_succ,mul_right_comm (2^b.length) 2 d.toNat]
        have := Mag.digit k j c
        omega
      · simp only [List.reverse_cons,List.append_assoc,List.singleton_append]
        exact .cons rfl t
end GraphRegularity.Gate.Divider
