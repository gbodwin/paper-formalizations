import PartRead
namespace GraphRegularity.Gate.Trial.Partition.Linear
open Machine Addr Cost PositiveSelector NotesBridge SelectorRun Batch
variable {n b s U : ℕ} {A : QMat n} {d : Fin n → ℕ} {L : DenseOptimizer n}
def unitCost (D : ℕ) := D+1+((D+1)*(D+1+1)+1+(D+1+1)+1)
theorem readOne {i D : ℕ} (h : i ≤ D) (x r : Store) (k : ℕ) :
    let u := Compact.encode (i:ℚ)
    u.length ≤ D+1+1 ∧
    Within read.step (unitCost D) (Tot.read (u++x) r k []) (.read x (u.reverse++r) (k+i) []) := by
  intro u
  let w := Compact.span (i:ℚ)
  have e : u = digits w i 1 ++ [.inl false] := by simp [u,w,Compact.encode,record,show ¬ (i:ℤ)<0 by omega]
  have hw : w ≤ D+1 := Compact.minimal (fits_bits (WL.natBit h))
  have v : i < 2^w := by simpa only [rep,Rat.num_natCast,Int.natAbs_natCast] using
    (Compact.fit (i:ℚ)).1
  have l := readDigits w i 1 (.inl false::x) r k []
  rw [List.append_nil] at l
  let z := .inl false::((digits w i 1).reverse++r)
  have p := (Select.convert v).lift (g:=read.step) (fun a => Tot.parse x z k a)
    (by intro a b e;simp only [read,e])
  rw [e]
  constructor
  · simp only [List.length_append,digits_length,List.length_singleton];omega
  · rw [List.append_assoc,List.reverse_append,List.append_assoc]
    refine (l.trans (.cons rfl (p.trans (.cons rfl (readAdd x z k i))))).mono ?_
    unfold unitCost
    gcongr
def records (l : List ℕ) := Compact.pack (l.map fun (i : ℕ) => (i:ℚ))
theorem readList {D : ℕ} (l : List ℕ) (h : l.sum ≤ D) (r : Store) (k : ℕ) :
    (records l).length ≤ l.length*(D+1+1) ∧
    Within read.step (l.length*unitCost D) (Tot.read (records l) r k [])
      (.read [] ((records l).reverse++r) (k+l.sum) []) := by
  induction l generalizing r k with
  | nil => simp only [List.length_nil,List.sum_nil,zero_mul];exact ⟨le_rfl,.exactT (.refl _)⟩
  | cons i l ih =>
    rw [List.sum_cons] at h
    obtain ⟨a,t⟩ := readOne (show i ≤ D by omega) (records l) r k
    obtain ⟨c,v⟩ := ih (by omega) ((Compact.encode (i:ℚ)).reverse++r) (k+i)
    rw [show records (i::l)=Compact.encode (i:ℚ)++records l by rfl,List.length_cons,
      List.length_append,List.sum_cons,List.reverse_append,List.append_assoc,←add_assoc,
      Nat.succ_mul,Nat.succ_mul,add_comm (l.length*unitCost D)]
    exact ⟨by omega,t.trans v⟩
end GraphRegularity.Gate.Trial.Partition.Linear
