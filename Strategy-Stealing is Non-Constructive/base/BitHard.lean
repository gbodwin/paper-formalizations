import BitProgram
import StrategyStealing
namespace Steal.Code.Tapes

theorem stream_cons (i : Nat) (xs : List Nat) :
    stream (i::xs) = marks i ++ false :: stream xs := by simp [stream]
theorem stream_injective (xs ys : List Nat) (h : stream xs = stream ys) : xs = ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons j ys => simp [stream] at h
  | cons i xs ih =>
    cases ys with
    | nil => simp [stream] at h
    | cons j ys =>
      have e := congrArg header h
      rw [stream_cons,stream_cons,parse,parse] at e
      have q := congrArg List.length (Prod.mk.inj e).1
      rw [marksLen,marksLen] at q
      rw [q,ih _ (Prod.mk.inj e).2]

theorem answerBit (y : List Nat) : (stream y).headD false = true ↔ y.headD 0 ≠ 0 := by
  cases y with
  | nil => simp [stream]
  | cons i y =>
    rw [stream_cons]
    cases i with
    | zero => simp [marks]
    | succ i => simp [marksInc]

open Poly
def factor (K : Nat) : Poly :=
  mul (c 100) (add (add (add (add var (mul var (mul var (c 2)))) (c K))
    (mul (add var (c 1)) (add var (c 1)))) (c 1))
def clock (p : Prog) := mul (add (c 1) p.bound) (factor p.overhead)

theorem bit_clock (p : Prog) (a : Table) :
    (machine p a.bits).2 ≤ (clock p).atN a.n :=
  Nat.le_trans (simulation p a).2.2 (Nat.mul_le_mul_right _
    (Nat.add_le_add_left (polynomial p a []) 1))

def BitHard (P : Search) :=
  ∀ L, PSPACE L → ∃ M : TM, ∃ t : Poly, ∃ g : Prog, ∃ budget : Poly, ∀ x,
  ∃ a : Table, ∃ q : P.Query,
    M.outputs t x a ∧
    (machine g a.bits).1 = stream (P.render q) ∧
    t.atN x.length + (machine g a.bits).2 + 1 ≤ budget.atN x.length ∧
    (∃ y, P.answers q y) ∧
    ∀ y, P.answers q y → ((stream y).headD false = true ↔ L x)

theorem equivalent (P : Search) : BitHard P ↔ SearchHard P := by
  constructor
  · intro h L l
    obtain ⟨M,t,g,b,k⟩ := h L l
    refine ⟨M,t,g,b,?_⟩
    intro x
    obtain ⟨a,q,w,e,c,s,d⟩ := k x
    obtain ⟨f,r⟩ := simulation g a
    have u := r.1
    refine ⟨a,q,w,stream_injective _ _ (f.symm.trans e),by omega,s,?_⟩
    exact fun y z => (answerBit y).symm.trans (d y z)
  · intro h L l
    obtain ⟨M,t,g,_,k⟩ := h L l
    refine ⟨M,t,g,add (add t ((clock g).subst t)) (c 1),?_⟩
    intro x
    obtain ⟨a,q,w,e,_,s,d⟩ := k x
    refine ⟨a,q,w,(simulation g a).1.trans (congrArg stream e),?_,s,
      fun y z => (answerBit y).trans (d y z)⟩
    obtain ⟨_,_,_,_,le⟩ := w
    exact Nat.add_le_add_right (Nat.add_le_add_left
      (Nat.le_trans (bit_clock g a) (substitute t (clock g) _ _ le)) _) 1

theorem theorem15_bits (hex : Hex.HexTheorem) (reisch : Reisch22) :
    BitHard SMMMove := (equivalent _).mpr (smm_hard hex reisch)
theorem theorem18_bits (grier : Grier27) :
    BitHard MPMove := (equivalent _).mpr (mp_hard grier)

/-- The equivalence concerns the two implementations of the fixed language.
    It cannot express every bit transduction, even copying the header twice. -/
def doubleHeader (xs : Bits) := (header xs).1 ++ (header xs).1 ++ [false]
theorem twice (a : Table) : doubleHeader a.bits = stream [a.n+a.n] := by
  have rep (i j : Nat) : marks (i+j) = marks i ++ marks j := by
    induction i with
    | zero => simp [marks]
    | succ i ih => rw [Nat.succ_add,marksInc,marksInc,ih,List.cons_append]
  simp only [doubleHeader,parse_table,stream_cons,rep,List.append_assoc]
  rfl
theorem restricted : ¬ ∃ p : Prog, ∀ a : Table, (machine p a.bits).1 = doubleHeader a.bits := by
  rintro ⟨p,h⟩
  let a : Table := ⟨p.overhead+1,fun _ _ => 0,fun _ _ => by decide⟩
  have e := stream_injective _ _ ((simulation p a).1.symm.trans ((h a).trans (twice a)))
  have m : a.n+a.n ∈ p.run a [] := by rw [e]; simp
  have u := wordBound p a [] (by intro x g; contradiction) _ m
  simp only [a] at u
  omega
end Steal.Code.Tapes
