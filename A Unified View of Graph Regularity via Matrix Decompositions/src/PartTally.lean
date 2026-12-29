import PartTag
import PartPool
namespace GraphRegularity.Gate.Trial.Partition.Looped
open Machine Addr Cost Handoff
variable {n k U κ : ℕ} {ε : ℚ} {g : Fin n → Fin n → Bool}
variable {V : Type} [DecidableEq V]
namespace Guard
theorem flag (g : Fin n → Fin n → Bool) (i : Fin n) :
    (Edges.cells g i (Key.vs n)).any id = flags g i := by
  apply Bool.eq_iff_iff.mpr
  simp only [Edges.cells,Key.vs,List.any_eq_true,List.mem_map,List.mem_finRange,true_and,id_eq,
    flags,TableRun.marked,decide_eq_true_eq,Finset.sum_pos_iff_of_nonneg (fun _ _ => Nat.zero_le _),
    Finset.mem_univ]
  simp [graphQ]
  apply exists_congr;intro j;cases g i j <;> simp
theorem diag (g : Fin n → Fin n → Bool) (i : Fin n) :
    tally (fun j => decide (j=i) && g i j) (Key.vs n) = (g i i).toNat := by
  rw [tally,Key.vs,← List.sum_toFinset _ (List.nodup_finRange n),List.toFinset_finRange]
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · simp
  · intro j _ hj; simp [hj]
def mass (g : Fin n → Fin n → Bool) (l : List (Fin n)) :=
  (l.map fun i => tally (g i) (Key.vs n)).sum
def packet (g : Fin n → Fin n → Bool) (l : List (Fin n)) : Scan :=
  let x := Edges.matrix g l (Key.vs n)
  ⟨l.length,(l.filter (flags g)).length,mass g l,tally (fun i => g i i) l,false,tags (flags g) l,x,Empty.stream x⟩
theorem unpack (g : Fin n → Fin n → Bool) (l : List (Fin n)) :
    (rows g l).foldr put zero = packet g l := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [show rows g (i::l)=none::(entry g i (Key.vs n)++rows g l) from rfl,List.foldr_cons,
      List.foldr_append,ih,line]
    have e (x y : Tape) : Empty.stream (x++y) = Empty.stream x++Empty.stream y := by
      simp [Empty.stream,Compact.pack]
    simp only [put,packet,flag,diag,Bool.or_false,Edges.matrix,List.flatMap_cons,List.length_cons,
      mass,List.map_cons,List.sum_cons,tags,e]
    have t : tally (fun j => g j j) (i::l) = (g i i).toNat+tally (fun j => g j j) l := rfl
    rw [t,List.filter_cons]
    cases flags g i <;> simp [add_comm]
end Guard
end GraphRegularity.Gate.Trial.Partition.Looped
