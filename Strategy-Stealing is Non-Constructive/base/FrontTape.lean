import LinkTape
namespace Steal.Single
open Code
variable {n : Nat} {M : TM} {x : Bits} {t : Tape} {u : Head (Cell n)}
def start (n : Nat) (x : Bits) : Head (Cell n) :=
  ⟨fun z => blank n (if z<0 then none else x[z.toNat]?),0⟩
structure Matches (u : Head (Cell n)) (t : Tape) : Prop where
  right : ∀ i : Nat, u.cells (u.pos+i) = blank n (t.right[i]?.getD none)
  left : ∀ i : Nat, u.cells (u.pos-1-i) = blank n (t.left[i]?.getD none)
theorem initial (n : Nat) (x : Bits) : Matches (start n x) ⟨[],x.map some⟩ := by
  constructor
  · intro i; simp [start]; cases x[i]? <;> rfl
  · intro i; simp [start,show (-1:Int)-i<0 by omega]
theorem headSym (l : List Sym) : l[0]?.getD none = l.headD none := by cases l <;> rfl
theorem Matches.current (h : Matches u t) : u.get.input = t.get := by
  have e := h.right 0; rw [headSym] at e; simp only [Int.natCast_zero,Int.add_zero] at e
  rw [Head.get,e]; rfl

theorem Matches.write (h : Matches u t) (v : Sym) (d : Dir) :
    Matches (u.edit (blank n v) d) (t.write v d) := by
  rcases d with _|(_|_) <;> constructor <;> intro i
  · cases i with
    | zero => simp [Head.edit,move,Tape.write]
    | succ i =>
      simp only [Head.edit,move,Tape.write,ite_eq_right (show u.pos+↑(i+1) ≠ u.pos by omega),List.getElem?_cons_succ,List.getElem?_tail]
      exact h.right (i+1)
  · simp only [Head.edit,move,Tape.write,ite_eq_right (show u.pos-1-i ≠ u.pos by omega)]
    exact h.left i
  · match i with
    | 0 =>
      have z := h.left 0
      simp [headSym,Head.edit,move,Tape.write,ite_eq_right (show u.pos-1 ≠ u.pos by omega)] at z ⊢; exact z
    | 1 => simp [Head.edit,move,Tape.write]
    | i+2 =>
      simp only [Head.edit,move,Tape.write,show u.pos-1+↑(i+2) = u.pos+↑(i+1) by omega,
        ite_eq_right (show u.pos+↑(i+1) ≠ u.pos by omega),List.getElem?_cons_succ,List.getElem?_tail]
      exact h.right (i+1)
  · simp only [Head.edit,move,Tape.write,show u.pos-1-1-i=u.pos-1-↑(i+1) by omega,
      ite_eq_right (show u.pos-1-↑(i+1) ≠ u.pos by omega),List.getElem?_tail]
    exact h.left (i+1)
  · simp only [Head.edit,move,Tape.write,show u.pos+1+i=u.pos+↑(i+1) by omega,
      ite_eq_right (show u.pos+↑(i+1) ≠ u.pos by omega),List.getElem?_tail]
    exact h.right (i+1)
  · cases i with
    | zero => simp [Head.edit,move,Tape.write]
    | succ i =>
      simp only [Head.edit,move,Tape.write,show u.pos+1-1-↑(i+1)=u.pos-1-i by omega,
        ite_eq_right (show u.pos-1-i ≠ u.pos by omega),List.getElem?_cons_succ]
      exact h.left i

def base (u : Head (Cell n)) : Base := ⟨fun z => (u.cells z).input,u.pos⟩
def reset : Store := fun _ => 0
theorem Matches.launch (h : Matches u t) :
    u.edit (origin n u.get.input) none = view n (base u) reset [] 0 := by
  have old (z : Int) : u.cells z = blank n (u.cells z).input := by
    by_cases l : u.pos ≤ z
    · have e := h.right (z-u.pos).toNat
      rw [show u.pos+↑(z-u.pos).toNat=z by omega] at e
      rw [e]; rfl
    · have e := h.left (u.pos-1-z).toNat
      rw [show u.pos-1-↑(u.pos-1-z).toNat=z by omega] at e
      rw [e]; rfl
  unfold Head.edit view
  congr 1
  · funext z
    by_cases e : z = u.pos
    · subst z; simp [sheet,base,origin,Head.get]; funext j; rfl
    · simp [sheet,base,e,show z-u.pos≠0 by omega]
      rw [show count (n:=n) reset (z-u.pos) = fun _ => false by funext j; unfold count reset; simp [show z-u.pos≠0 by omega]]
      exact old z
  · simp [base,move]
theorem Matches.table {a : Table} (h : Matches u t)
    (e : t.right.take a.bits.length = a.bits.map some) : Prefix (base u) a := by
  intro i v f
  have d := (List.getElem?_eq_some_iff.mp f).choose
  have z := congrArg (fun l : List Sym => l[i]?) e
  simp only [List.getElem?_take,d,↓reduceIte,List.getElem?_map,f,Option.map_some] at z
  simp [base,Base.read,h.right,z,blank]

def fromInput (M : TM) (c : Listing n) (x : Bits) : State (link M c) :=
  ((link M c).start,start n x)
theorem front (M : TM) (c : Listing n) (x : Bits) (k : Nat) :
    ∃ u, Matches u (M.run x k).2 ∧
      Walk (link M c) (fromInput M c x) (Sum.inl (M.run x k).1,u) k := by
  induction k with
  | zero => exact ⟨_,initial n x,.stop⟩
  | succ k ih =>
    obtain ⟨u,h,w⟩ := ih
    rw [TM.run]
    generalize M.run x k = z at *
    rcases z with ⟨q,t⟩
    dsimp only
    cases e : M.action q t.get with
    | inl v => exact ⟨u,h,w.more (by omega)⟩
    | inr z =>
      obtain ⟨q',v,d⟩ := z
      have s : step M c (.inl q) u.get = some (.inl q',blank n v,d) := by
        rw [step,h.current,e]
      exact ⟨_,h.write v d,w.chain (.step s .stop)⟩

theorem startCode (c : Listing n) {a : Table} {t : Poly} (e : M.outputs t x a) :
    ∃ b, Prefix b a ∧ Walk (link M c) (fromInput M c x)
      (pc M c 0,view n b reset [] 0) (t.atN x.length+1) := by
  obtain ⟨k,l,g,d,_⟩ := e
  obtain ⟨u,h,w⟩ := front M c x k
  refine ⟨base u,h.table d,?_⟩
  have s : step M c (.inl (M.run x k).1) u.get =
      some (pc M c 0,origin n u.get.input,none) := by
    rw [step,h.current,show M.action (M.run x k).1 (M.run x k).2.get = .inl true from g]
  rw [← h.launch]
  exact (w.more l).chain (.step s .stop)
end Steal.Single
