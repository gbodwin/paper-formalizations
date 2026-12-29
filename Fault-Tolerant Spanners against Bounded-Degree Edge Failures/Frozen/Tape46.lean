prelude
import Radix46
namespace Bits46
open JointCover Host Fabric
def words : Nat → List (List Bool)
  | 0 => [[]]
  | n+1 => (words n).map (false :: ·) ++ (words n).map (true :: ·)

def number (w : Nat) : List Bool → Nat
  | [] => 0
  | v::vs => (if v then 2^(w-1) else 0) + number (w-1) vs

theorem enumerate (w : Nat) : (words w).map (number w) = List.range (2^w) := by
  induction w with
  | zero => rfl
  | succ w ih =>
    rw [words,List.map_append,List.map_map,List.map_map,Nat.pow_succ,Nat.mul_two,List.range_add]
    simp only [Function.comp_def,number,Bool.false_eq_true,↓reduceIte,Nat.zero_add,Nat.add_sub_cancel]
    rw [ih,← ih,List.map_map]
    rfl

def bits (n : Nat) := n.log2+1
def tapes (w : Nat) : Nat → List (List (List Bool))
  | 0 => [[]]
  | k+1 => (words w).flatMap fun r => (tapes w k).map (r :: ·)

def trial (n : Nat) : List (List Bool) → Option Nat
  | [] => none
  | b::bs =>
    let i := number (bits n) b
    if i < n then some i else trial n bs

theorem tape_len (w k : Nat) : (tapes w k).length = (2^w)^k := by
  have h := congrArg List.length (enumerate w)
  simp only [List.length_range,List.length_map] at h
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [tapes,List.length_flatMap]
    change mass (words w) _ = _
    simp [ih,mconst,h,Nat.pow_succ,Nat.mul_comm]

theorem width {r : List Bool} {w : Nat} (hr : r ∈ words w) : r.length = w := by
  induction w generalizing r with
  | zero => simp [words] at hr;subst r;rfl
  | succ w ih =>
    rcases List.mem_append.mp hr with h|h <;>
      obtain ⟨s,hs,rfl⟩ := List.mem_map.mp h <;> exact congrArg Nat.succ (ih hs)

theorem count_bits {k w : Nat} {t : List (List Bool)} (ht : t ∈ tapes w k) :
    t.length = k ∧ mass t List.length = k*w := by
  induction k generalizing t with
  | zero => simp [tapes] at ht;subst t;exact ⟨rfl,(Nat.zero_mul _).symm⟩
  | succ k ih =>
    obtain ⟨r,hr,h⟩ := List.mem_flatMap.mp ht
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp h
    obtain ⟨u,v⟩ := ih hs
    rw [List.length_cons,u,mcons,width hr,v,Nat.succ_mul,Nat.add_comm]
    exact ⟨rfl,Nat.add_comm _ _⟩

def box (n : Nat) := 2^(bits n)
def rem (n : Nat) := box n - n

theorem parts (n : Nat) : n + rem n = box n :=
  Nat.add_sub_of_le (Nat.le_of_lt Nat.lt_log2_self)

theorem half {n : Nat} (h : 0 < n) (k : Nat) :
    rem n ^ k * 2^k ≤ box n ^ k := by
  have h1 : box n ≤ n*2 := by
    rw [box,bits,Nat.pow_succ]
    exact Nat.mul_le_mul_right _ (Nat.log2_self_le (Nat.ne_of_gt h))
  rw [← Nat.mul_pow]
  apply Nat.pow_le_pow_left
  have := parts n
  omega

def scale (n : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => box n ^ k + rem n * scale n k

theorem split_size (n k : Nat) : scale n k * n + rem n^k = box n^k := by
  induction k with
  | zero => simp [scale]
  | succ k ih =>
    rw [scale,Nat.add_mul,Nat.mul_assoc,show rem n^(k+1) = rem n * rem n^k from Nat.pow_succ',Nat.add_assoc,
      ← Nat.mul_add,ih,Nat.mul_comm (rem n),← Nat.mul_add,parts,Nat.pow_succ]

theorem step (n k : Nat) (g : Option Nat → Nat) :
    mass (tapes (bits n) (k+1)) (fun t => g (trial n t)) =
    box n^k * mass (List.range n) (fun i => g (some i)) +
    rem n * mass (tapes (bits n) k) (fun t => g (trial n t)) := by
  rw [tapes,mjoin]
  simp only [mapMass,trial]
  let f := fun i => mass (tapes (bits n) k) (fun s => g (if i < n then some i else trial n s))
  change mass (words (bits n)) (fun b => f (number (bits n) b)) = _
  rw [← mapMass,enumerate,← show n + rem n = 2^bits n from parts n,List.range_add,appMass,mapMass]
  congr 1
  · rw [← Tickets.leftScale]
    apply list_congr
    intro i hi
    simp only [f,List.mem_range.mp hi,↓reduceIte,mconst,tape_len,box]
  · rw [← List.length_range (n := rem n),← mconst,List.length_range]
    apply list_congr
    intro i _
    simp only [f,show ¬ n+i < n by omega,↓reduceIte]

theorem exact_tape (n k : Nat) (g : Option Nat → Nat) :
    mass (tapes (bits n) k) (fun t => g (trial n t)) =
    scale n k * mass (List.range n) (fun i => g (some i)) + rem n^k * g none := by
  induction k with
  | zero => simp [tapes,trial,scale]
  | succ k ih =>
    rw [step,ih,scale,Nat.mul_add,Nat.add_mul,Nat.mul_assoc,show rem n^(k+1) = rem n * rem n^k from Nat.pow_succ',
      Nat.mul_assoc,Nat.add_assoc]
end Bits46
