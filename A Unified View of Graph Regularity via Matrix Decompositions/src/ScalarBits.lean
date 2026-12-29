import RoundTrace
namespace GraphRegularity.Gate.Mag
def signed (s : Bool) (u : ℕ) : ℤ := if s then -(u:ℤ) else (u:ℤ)
def borrow (a b c : Bool) := high (!a) b c
theorem digit (a b c : Bool) :
    (sumBit a b c).toNat + b.toNat + c.toNat = a.toNat + 2*(borrow a b c).toNat := by
  cases a <;> cases b <;> cases c <;> decide

inductive State where
  | loop (a b : Tape) (c d e : Bool) (u v z : Tape)
  | pick (c d e : Bool) (u v z : Tape)
  | clean (s : Bool) (keep p q out : Tape)
  | done (s : Bool) (out : Tape)
deriving Repr

def step (i j : Bool) : State → Option State
  | .loop (x::a) (y::b) c d e u v z =>
      some (.loop a b (high x y c) (borrow x y d) (borrow y x e)
        (sumBit x y c::u) (sumBit x y d::v) (sumBit y x e::z))
  | .loop [] [] c d e u v z => some (.pick c d e u v z)
  | .pick c d _ u v z =>
      some (if i = j then .clean i (c::u) (false::v) (false::z) []
        else if d then .clean j (false::z) (c::u) (false::v) []
        else .clean i (false::v) (c::u) (false::z) [])
  | .clean s (x::a) (_::p) (_::q) out => some (.clean s a p q (x::out))
  | .clean s [] [] [] out => some (.done s out)
  | _ => none

variable (i j : Bool)
theorem cleanT (s : Bool) (a p q out : Tape) (hp : p.length = a.length)
    (hq : q.length = a.length) :
    Trace (step i j) (a.length+1) (.clean s a p q out) (.done s (a.reverse ++ out)) := by
  induction a generalizing p q out with
  | nil =>
    simp at hp hq
    subst p q
    exact .cons rfl (.refl _)
  | cons x a ih =>
    cases p <;> cases q <;> simp at hp hq
    rw [List.reverse_cons,List.append_assoc,List.singleton_append]
    exact .cons rfl (ih _ _ _ hp hq)

theorem loopT (a b : Tape) (h : b.length = a.length) (c d e : Bool) (u v z : Tape) :
    ∃ (C D E : Bool) (U V Z : Tape),
      U.length = a.length ∧ V.length = a.length ∧ Z.length = a.length ∧
      val U + 2^a.length*C.toNat = val a + val b + c.toNat ∧
      val V + val b + d.toNat = val a + 2^a.length*D.toNat ∧
      val Z + val a + e.toNat = val b + 2^a.length*E.toNat ∧
      Trace (step i j) (a.length+1) (.loop a b c d e u v z)
        (.pick C D E (U.reverse ++ u) (V.reverse ++ v) (Z.reverse ++ z)) := by
  induction a generalizing b c d e u v z with
  | nil =>
    simp at h
    subst b
    exact ⟨c,d,e,[],[],[],rfl,rfl,rfl,by simp [val],by simp [val],by simp [val],
      .cons rfl (.refl _)⟩
  | cons x a ih =>
    cases b with
    | nil => simp at h
    | cons y b =>
      obtain ⟨C,D,E,U,V,Z,hu,hv,hz,p,q,r,t⟩ := ih b (by simpa using h)
        (high x y c) (borrow x y d) (borrow y x e)
        (sumBit x y c::u) (sumBit x y d::v) (sumBit y x e::z)
      refine ⟨C,D,E,sumBit x y c::U,sumBit x y d::V,sumBit y x e::Z,
        by simp [hu],by simp [hv],by simp [hz],?_,?_,?_,?_⟩
      · rw [val,val,val,List.length_cons,pow_succ,mul_right_comm (2^a.length) 2 C.toNat]
        have := adder x y c
        omega
      · rw [val,val,val,List.length_cons,pow_succ,mul_right_comm (2^a.length) 2 D.toNat]
        have := digit x y d
        omega
      · rw [val,val,val,List.length_cons,pow_succ,mul_right_comm (2^a.length) 2 E.toNat]
        have := digit y x e
        omega
      · simp only [List.reverse_cons,List.append_assoc,List.singleton_append]
        exact .cons rfl t
end GraphRegularity.Gate.Mag
