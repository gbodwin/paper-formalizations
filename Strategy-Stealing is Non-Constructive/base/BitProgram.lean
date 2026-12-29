import BitEval
namespace Steal.Code.Tapes
/-- Output is a write-only stream. The pair records the trace of writes
and the bit charge. Concatenation composes traces. -/
def sweep (f : Bits → Timed) : Bits → Bits → Timed
| [],_ => ([],0)
| _::xs,k =>
  let first := f k
  let next := sweep f xs (true::k)
  (first.1 ++ next.1,(1+first.2)+next.2)

theorem sweep_spec (n k : Nat) (f : Bits → Timed) :
    sweep f (marks n) (marks k) =
      ((List.finRange n).flatMap fun i => (f (marks (k+i.val))).1,
       ((List.finRange n).map fun i => 1+(f (marks (k+i.val))).2).sum) := by
  induction n generalizing k with
  | zero => rfl
  | succ n ih =>
    rw [marksInc,sweep,← marksInc,ih,List.finRange_succ]
    simp only [List.flatMap_cons,List.flatMap_map,List.map_cons,List.map_map,List.sum_cons,
      Function.comp_def,Fin.val_zero,Fin.val_succ,Nat.add_zero]
    simp only [Nat.add_assoc,Nat.add_comm 1]

def emitTime (x : Timed) := (x.1 ++ [false],x.2 + 2*(x.1.length+1))
def code (n d : Bits) (r : Work) : Prog → Timed
| .empty => ([],1)
| .emit e => emitTime (runTerm n d r e)
| .seq p q =>
  let u := code n d r p
  let v := code n d r q
  (u.1 ++ v.1,1+u.2+v.2)
| .branch e p q =>
  let u := runTerm n d r e
  let v := if one u.1 then code n d r p else code n d r q
  (v.1,u.2+2*(u.1.length+1)+v.2)
| .loop p =>
  let u := sweep (fun k => code n d (k::r) p) n []
  (u.1,2*(n.length+1)+u.2)
abbrev go (a : Table) (r : List Nat) := code (marks a.n) (data a) (r.map marks)
theorem loop_eq (a : Table) (r : List Nat) (p : Prog) :
    go a r (.loop p) =
      ((List.finRange a.n).flatMap fun i => (go a (i.val::r) p).1,
       2*(a.n+1) + ((List.finRange a.n).map fun i => 1+(go a (i.val::r) p).2).sum) := by
  unfold go
  rw [code,show ([] : Bits) = marks 0 from rfl,sweep_spec a.n 0]
  simp [List.map_cons]

theorem branch_eq (a : Table) (r : List Nat) (e : Term) (p q : Prog) :
    go a r (.branch e p q) =
    let v := if e.val a r = 1 then go a r p else go a r q
    (v.1,(exec a r e).2+2*(e.val a r + 1)+v.2) := by
  have h := value a r e
  unfold go exec at *
  rw [code]
  simp [h,one_eq]

theorem outputs (p : Prog) (a : Table) (r : List Nat) :
    (go a r p).1 = stream (p.run a r) := by
  induction p generalizing r with
  | empty => rfl
  | emit e =>
    change (exec a r e).1 ++ [false] = _
    rw [value]; simp [stream,Prog.run]
  | seq p q ih jh =>
    change (go a r p).1 ++ (go a r q).1 = _
    rw [ih,jh,Prog.run]; simp [stream]
  | branch e p q ih jh =>
    rw [branch_eq,Prog.run]
    split
    · exact ih _
    · exact jh _
  | loop p ih =>
    rw [loop_eq,Prog.run]
    simp only [ih,stream,List.flatMap_assoc]

def Fits (u x t : Nat) := x ≤ t ∧ t ≤ x*u
theorem unit_pos (a K : Nat) : 1 ≤ unitCost a K := by unfold unitCost; omega
theorem Fits.plus {u x t y v : Nat} (a : Fits u x t) (b : Fits u y v) :
    Fits u (x+y) (t+v) := by
  unfold Fits at *
  rw [Nat.add_mul]; omega
theorem Fits.sum {X : Type} {u : Nat} (L : List X) (f g : X → Nat)
    (h : ∀ i, Fits u (f i) (g i)) :
    Fits u (L.map f).sum (L.map g).sum := by
  induction L with
  | nil => simp [Fits]
  | cons i xs ih =>
    rw [List.map_cons,List.map_cons,List.sum_cons,List.sum_cons]
    exact (h i).plus ih
theorem fitsOne (n K : Nat) : Fits (unitCost n K) 1 1 :=
  ⟨Nat.le_refl _,by rw [Nat.one_mul]; exact unit_pos _ _⟩
theorem fitsCopy (n K m : Nat) (h : m ≤ n+K) :
    Fits (unitCost n K) 1 (2*(m+1)) := by unfold Fits unitCost; omega

theorem prog_cost (p : Prog) (a : Table) (r : List Nat) (v : Valid a r) (K : Nat)
    (lim : p.overhead ≤ K) : Fits (unitCost a.n K) (p.time a r) (go a r p).2 := by
  induction p generalizing r with
  | empty => exact fitsOne _ _
  | emit e =>
    have sm : e.val a r ≤ a.n + K := Nat.le_trans (termBound a r v e) (Nat.add_le_add_left lim _)
    change Fits _ (e.cost+1) ((exec a r e).2 + 2*((exec a r e).1.length+1))
    rw [value,marksLen]
    exact Fits.plus (calc_cost _ _ v e K lim) (fitsCopy _ _ _ sm)
  | seq p q ih jh =>
    rw [Prog.overhead] at lim
    exact ((fitsOne _ _).plus (ih r v (by omega))).plus (jh r v (by omega))
  | branch e p q ih jh =>
    rw [Prog.overhead] at lim
    have h : e.overhead ≤ K := by omega
    have sm := Nat.le_trans (termBound a r v e) (Nat.add_le_add_left h a.n)
    have u := Fits.plus (calc_cost _ _ v e K h) (fitsCopy _ _ _ sm)
    rw [branch_eq,Prog.time]
    split
    · exact u.plus (ih r v (by omega))
    · exact u.plus (jh r v (by omega))
  | loop p ih =>
    rw [loop_eq,Prog.time]
    apply Fits.plus (fitsCopy _ _ _ (Nat.le_add_right _ _))
    apply Fits.sum
    intro i
    apply Fits.plus (fitsOne _ _)
    apply ih _ _ lim
    intro y m
    rcases List.mem_cons.mp m with e|m
    · exact e.symm ▸ i.isLt
    · exact v y m

def machine (p : Prog) (src : Bits) :=
  let (n,d) := header src
  let t := code n d [] p
  (t.1,2*(n.length+1)+t.2)
theorem simulation (p : Prog) (a : Table) :
    (machine p a.bits).1 = stream (p.run a []) ∧
    Fits (unitCost a.n p.overhead) (1+p.time a []) (machine p a.bits).2 := by
  unfold machine
  rw [parse_table]
  refine ⟨outputs p a [],?_⟩
  simp only [marksLen]
  exact Fits.plus (fitsCopy _ _ _ (Nat.le_add_right _ _))
    (prog_cost p a [] (by intro x h; contradiction) _ (Nat.le_refl _))
end Steal.Code.Tapes
