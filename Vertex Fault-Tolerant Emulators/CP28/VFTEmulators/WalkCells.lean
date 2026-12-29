import VFTEmulators.CheckpointFifteen
namespace VFTEmulators.Stream
open Finset Live Length
open scoped Classical
noncomputable section
variable {V : Type} [DecidableEq V] [Fintype V]

abbrev Cell (V : Type) := V × V × Bool
abbrev History (V : Type) := List (Sym2 V)

variable (h : History V) (e : Sym2 V) (b : ℕ) (v : V)

def finish (x y : V) (seen : Bool) (l : List V) :=
  (x::y::l).getLast? = some v ∧
    (seen = true ∨ e ∈ chainEdges (x::y::l)) ∧
    (x::y::l).IsChain (Adj h.toFinset) ∧ localAt b h (x::y::l)

omit [Fintype V] in
theorem loc3 (x y z : V) (l : List V) :
    localAt b h (x::y::z::l) ↔
    bucket b h y s(x,y) = bucket b h y s(y,z) ∧ localAt b h (y::z::l) := by
  constructor
  · intro m
    exact ⟨m [] l x y z rfl,fun a r u w t eq => m (x::a) r u w t (congrArg (List.cons x) eq)⟩
  rintro ⟨q,m⟩ (_|⟨c,a⟩) r u w t eq
  · simp at eq
    obtain ⟨rfl,rfl,rfl,rfl⟩ := eq
    exact q
  exact m a r u w t (List.cons.inj eq).2

omit [Fintype V] in
theorem finish_next (x y z : V) (seen : Bool) (l : List V) :
    finish h e b v x y seen (z::l) ↔
    (Adj h.toFinset x y ∧ bucket b h y s(x,y) = bucket b h y s(y,z)) ∧
      finish h e b v y z (seen || decide (e = s(x,y))) l := by
  have eq : chainEdges (x::y::z::l) = s(x,y) :: chainEdges (y::z::l) := rfl
  simp only [finish,loc3,eq,List.mem_cons,Bool.or_eq_true,decide_eq_true_eq,
    List.isChain_cons_cons,List.getLast?_cons_cons]
  tauto

def layer : ℕ → Cell V → ℕ
  | 0 => Dual.freeze fun c => if Adj h.toFinset c.1 c.2.1 ∧ c.2.1 = v ∧
       (c.2.2 = true ∨ e = s(c.1,c.2.1)) then 1 else 0
  | i+1 =>
    let prev := layer i
    Dual.freeze fun c => ∑ z : V,
      if Adj h.toFinset c.1 c.2.1 ∧
          bucket b h c.2.1 s(c.1,c.2.1) = bucket b h c.2.1 s(c.2.1,z)
      then prev (c.2.1,z,c.2.2 || decide (e = s(c.1,c.2.1))) else 0

def total (u : V) (i : ℕ) :=
  let tab := layer h e b v i
  ∑ y, tab (u,y,false)

def uncons (V : Type) (i : ℕ) : V × List.Vector V i ≃ List.Vector V (i+1) where
  toFun a := List.Vector.cons a.1 a.2
  invFun z := (z.head,z.tail)
  left_inv := by intro a;simp
  right_inv := List.Vector.cons_head_tail

theorem cell_count (i : ℕ) (x y : V) (seen : Bool) :
    layer h e b v i (x,y,seen) =
      ∑ l : List.Vector V i, if finish h e b v x y seen l.toList then 1 else 0 := by
  induction i generalizing x y seen with
  | zero =>
    have loc : localAt b h [x,y] := by
      intro a c u w t eq
      have len := congrArg List.length eq
      simp only [List.length_cons,List.length_append,List.length_nil] at len
      omega
    let : Unique (List.Vector V 0) := ⟨⟨List.Vector.nil⟩,List.Vector.eq_nil⟩
    rw [layer,Dual.frozen,Fintype.sum_unique]
    rw [List.Vector.eq_nil (default : List.Vector V 0)]
    simp [finish,chainEdges,loc,and_assoc,and_comm]
  | succ i ih =>
    rw [layer,Dual.frozen,← Equiv.sum_comp (uncons V i),Fintype.sum_prod_type]
    apply sum_congr rfl
    intro z _
    simp only [uncons,Equiv.coe_fn_mk,List.Vector.toList_cons,finish_next,ih]
    split <;> simp_all only [true_and,false_and,ite_false,sum_const_zero]

abbrev Group (V : Type) (k : ℕ) := Sym2 V × (V × V) × Fin k

def eligible {k : ℕ} (a : Group V k) (h : History V) (b : ℕ) :=
  (univ : Finset (Idx V a.2.2.val)).filter fun w =>
    w.1 = a.1 ∧ completed b k h a.1 w.2.toList a.2.1.1 a.2.1.2

theorem total_eq {k : ℕ} (a : Group V k) :
    total h a.1 b a.2.1.2 a.2.1.1 a.2.2.val = (eligible a h b).card := by
  obtain ⟨u,⟨x,y⟩,i⟩ := a
  simp only [total,eligible,card_filter,Idx,Fintype.sum_prod_type,ite_and,
    ← ite_sum_zero,Finset.sum_ite_eq',mem_univ,ite_true]
  rw [← Equiv.sum_comp (uncons V (i.val+1)),Fintype.sum_prod_type]
  simp only [uncons,Equiv.coe_fn_mk,List.Vector.toList_cons,completed,List.head?_cons,
    Option.some.injEq,ite_and,← ite_sum_zero,Finset.sum_ite_eq',mem_univ,ite_true]
  rw [← Equiv.sum_comp (uncons V i.val),Fintype.sum_prod_type]
  apply sum_congr rfl
  intro z _
  rw [cell_count]
  apply sum_congr rfl
  intro l _
  simp [uncons,finish,List.Vector.toList_length,show i.val+2 ≤ k+1 by omega,ite_and]
end
end VFTEmulators.Stream
