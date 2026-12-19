import OnlineReachabilityPreservers.WindowStripReduced

/-! The finite action reflects short relations in any monoid obeying
the level addition and neighboring commutation rules. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.WindowStrip

variable {n d limit : ℕ} {M : Type*} [Monoid M]

structure Model (n d : ℕ) (M : Type*) [Monoid M] where
  gen : Fin n → ZMod d → M
  zero : ∀ i, gen i 0 = 1
  add : ∀ i a b, gen i (a+b) = gen i a * gen i b
  swap : ∀ i j, ¬ Apart i j → ∀ a b, gen i a * gen j b = gen j b * gen i a

def action (limit : ℕ) : Model n d (Group n limit d) :=
  ⟨shift limit,shift_zero,shift_add,fun _ _ h => commute h⟩

namespace Model
variable (m : Model n d M)
def eval (w : Word n d) := (w.map fun u => m.gen u.1 u.2).prod

@[simp] theorem empty : m.eval [] = 1 := rfl
@[simp] theorem cons (a : Letter n d) (l : Word n d) :
    m.eval (a::l) = m.gen a.1 a.2 * m.eval l := rfl

private theorem shorten_head {a : Letter n d} {l : Word n d} (h : ¬ Clear a.1 l) :
    ∃ w : Word n d, w.length ≤ l.length ∧ m.eval (a::l) = m.eval w ∧
      read limit (a::l) = read limit w := by
  induction l with
  | nil => exact (h trivial).elim
  | cons b l ih =>
    rw [Clear] at h
    have near := not_or.mp h |>.1
    by_cases eq : a.1 = b.1
    · refine ⟨(b.1,a.2+b.2)::l,le_rfl,?_,?_⟩
      · simp only [cons,eq,m.add,mul_assoc]
      simp only [read_cons,eq,shift_add,mul_assoc]
    obtain ⟨w,len,one,two⟩ := ih (fun cl => h (.inr ⟨eq,near,cl⟩))
    refine ⟨b::w,Nat.succ_le_succ len,?_,?_⟩
    · rw [cons,cons,← mul_assoc,m.swap _ _ near,mul_assoc,← cons,one,cons]
    rw [read_cons,read_cons,← mul_assoc,commute near,mul_assoc,← read_cons,two,read_cons]

private theorem shorten {l : Word n d} (bad : ¬ Reduced l) :
    ∃ w : Word n d, w.length < l.length ∧ m.eval l = m.eval w ∧
      read limit l = read limit w := by
  induction l with
  | nil => exact (bad trivial).elim
  | cons a l ih =>
    by_cases zero : a.2 = 0
    · exact ⟨l,Nat.lt_succ_self _,by simp [zero,m.zero],by simp [zero]⟩
    by_cases free : Clear a.1 l
    · obtain ⟨w,len,one,two⟩ := ih (fun h => bad ⟨zero,free,h⟩)
      exact ⟨a::w,Nat.succ_lt_succ len,by rw [cons,one,cons],by rw [read_cons,two,read_cons]⟩
    obtain ⟨w,len,one,two⟩ := shorten_head (limit := limit) m (a := a) free
    exact ⟨w,Nat.lt_succ_of_le len,one,two⟩

theorem transfer_seed [Nontrivial (ZMod d)] (l : Word n d)
    (short : l.length ≤ limit) (loop : read limit l seed = seed) : m.eval l = 1 := by
  induction l using WellFounded.induction (measure (fun w : Word n d => w.length)).wf with
  | h l ih =>
    by_cases red : Reduced l
    · have empty : l = [] := by_contra fun ne => reduced_moves_seed l short red ne loop
      rw [empty,m.empty]
    obtain ⟨w,len,one,two⟩ := shorten (limit := limit) m red
    exact one.trans (ih w len (le_trans len.le short) (by rw [← two,loop]))

theorem transfer [Nontrivial (ZMod d)] (l : Word n d)
    (short : l.length ≤ limit) (loop : read limit l = 1) : m.eval l = 1 :=
  m.transfer_seed l short (by rw [loop];rfl)

end Model
end OnlineReachabilityPreservers.WindowStrip
