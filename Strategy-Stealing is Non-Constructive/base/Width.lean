import Machine
namespace Steal.Code

theorem readBound (a : Table) (x y : Nat) : a.read x y ≤ 2 := by
  unfold Table.read
  split
  · split
    · exact a.small _ _
    · decide
  · decide

def Term.overhead : Term → Nat
| .const n => n
| .dim | .idx _ => 0
| .inc x => x.overhead + 1
| .read x y | .eq x y | .conj x y | .disj x y => 2 + x.overhead + y.overhead

theorem bitSmall (b : Bool) : bit b ≤ 1 := by cases b <;> decide
def Valid (a : Table) (r : List Nat) := ∀ x, x ∈ r → x < a.n

theorem termBound (a : Table) (r : List Nat) (h : Valid a r) (e : Term) :
    e.val a r ≤ a.n + e.overhead := by
  induction e with
  | const x => exact Nat.le_add_left _ _
  | dim => exact Nat.le_refl _
  | idx k =>
    simp only [Term.val,Term.overhead]
    cases g : r[k]? with
    | none => exact Nat.zero_le _
    | some x => exact Nat.le_of_lt (h x (List.mem_of_getElem? g))
  | inc _ ih => exact Nat.succ_le_succ ih
  | read =>
    rw [Term.val,Term.overhead]
    apply Nat.le_trans (readBound _ _ _)
    omega
  | eq | conj | disj =>
    rw [Term.val,Term.overhead]
    apply Nat.le_trans (bitSmall _)
    omega

def Prog.overhead : Prog → Nat
| .empty => 0
| .emit e => e.overhead
| .seq p q => p.overhead + q.overhead
| .branch e p q => e.overhead + p.overhead + q.overhead
| .loop p => p.overhead

theorem wordBound (p : Prog) (a : Table) (r : List Nat) (h : Valid a r) (v : Nat) :
    v ∈ p.run a r → v ≤ a.n + p.overhead := by
  induction p generalizing r with
  | empty => simp [Prog.run]
  | emit e =>
    rw [Prog.run,List.mem_singleton,Prog.overhead]
    rintro rfl
    exact termBound _ _ h e
  | seq p q ih jh =>
    rw [Prog.run,List.mem_append,Prog.overhead]
    rintro (mem|mem)
    · have := ih r h mem; omega
    · have := jh r h mem; omega
  | branch e p q ih jh =>
    rw [Prog.run,Prog.overhead]
    split
    · intro mem; have := ih r h mem; omega
    · intro mem; have := jh r h mem; omega
  | loop p ih =>
    rw [Prog.run,List.mem_flatMap]
    rintro ⟨i,_,mem⟩
    apply ih _ _ mem
    intro x m
    rcases List.mem_cons.mp m with eq|m
    · exact eq.symm ▸ i.isLt
    · exact h x m

theorem tableLength (a : Table) : a.bits.length = a.n + (1+a.n*(a.n*2)) := by
  have flat {X Y : Type} (L : List X) (f : X → List Y) (k : Nat)
      (h : ∀ x, (f x).length = k) : (L.flatMap f).length = L.length * k := by
    induction L with
    | nil => simp
    | cons i L ih =>
      rw [List.flatMap_cons,List.length_append,h,ih,List.length_cons,Nat.succ_mul,Nat.add_comm]
  unfold Table.bits
  rw [List.length_append,List.length_replicate,List.length_cons,flat _ _ (a.n*2) ?_,
    List.length_finRange,Nat.add_comm _ 1]
  intro i
  rw [flat _ _ 2 (fun _ => rfl),List.length_finRange]
end Steal.Code
