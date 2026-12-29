prelude
import Batch38

namespace Bits46
open JointCover Fabric Host
variable {I A : Type}
abbrev Row (I : Type) := List (Nat × I)
def base (r : Row I) := mass r Prod.fst
def flat (r : Row I) := r.flatMap fun z => List.replicate z.1 z.2

def scan (d : I) : Row I → Nat → I × Nat
  | [], _ => (d,0)
  | (m,x)::xs,i =>
    if i < m then (x,1) else
      let o := scan d xs (i-m)
      (o.1,o.2+1)

theorem scans (d : I) (r : Row I) (i : Nat) : (scan d r i).2 ≤ r.length := by
  induction r generalizing i with
  | nil => exact Nat.le_refl 0
  | cons x r ih =>
    cases x
    rw [scan,List.length_cons]
    split
    · exact Nat.succ_le_succ (Nat.zero_le _)
    · exact Nat.succ_le_succ (ih _)

theorem flat_len (r : Row I) : (flat r).length = base r := by
  simp [flat,List.length_flatMap,base,mass]

theorem scan_law (r : Row I) (d : I) (w : I → Nat) :
    mass (List.range (base r)) (fun i => w (scan d r i).1) = mass (flat r) w := by
  induction r with
  | nil => rfl
  | cons z r ih =>
    obtain ⟨m,x⟩ := z
    rw [show base ((m,x)::r) = m + base r from mcons _ _ _,List.range_add,
      appMass,mapMass,show flat ((m,x)::r) = List.replicate m x ++ flat r by rfl,appMass]
    congr 1
    · rw [list_congr (g := fun _ => w x) (fun i hi => by simp [scan,List.mem_range.mp hi])]
      rw [mconst,List.length_range];simp [mass,List.sum_replicate_nat]
    · rw [← ih]
      apply list_congr
      intro i _
      simp [scan,show ¬ m+i < m by omega]

theorem rectangle (b n : Nat) (g : Nat → Nat → Nat) :
    mass (List.range (n*b)) (fun i => g (i%b) (i/b)) =
    mass (List.range b) (fun j => mass (List.range n) (g j)) := by
  induction n with
  | zero => simp [mconst]
  | succ n ih =>
    rw [Nat.succ_mul,List.range_add,appMass,ih,mapMass,List.range_succ]
    simp only [appMass,mcons,mnil,Nat.add_zero,mplus]
    congr 1
    apply list_congr
    intro i hi
    have h := List.mem_range.mp hi
    rw [Nat.add_comm,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt h,
      Nat.add_mul_div_right _ _ (Nat.zero_lt_of_lt h),Nat.div_eq_of_lt h,Nat.zero_add]

variable [DecidableEq A]
def space (p : A → Row I) (xs : List A) := (xs.map fun a => base (p a)).prod
def records (p : A → Row I) (xs : List A) := mass xs fun a => (p a).length
def ideal (d : I) (p : A → Row I) := Tickets.law d (fun a => flat (p a))

def unpack (d : I) (p : A → Row I) : List A → Nat → (A → I) × Nat
  | [],_ => (fun _ => d,0)
  | a::xs,i =>
    let b := base (p a)
    let r := scan d (p a) (i%b)
    let t := unpack d p xs (i/b)
    (Tickets.put a r.1 t.1,r.2+t.2)

theorem work (p : A → Row I) (xs : List A) (d : I) (i : Nat) :
    (unpack d p xs i).2 ≤ records p xs := by
  induction xs generalizing i with
  | nil => exact Nat.le_refl 0
  | cons a xs ih => exact Nat.add_le_add (scans _ _ _) (ih _)

theorem card (p : A → Row I) (xs : List A) (d : I) :
    (ideal d p xs).length = space p xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    unfold ideal at *
    rw [Tickets.step,flat_len,ih]
    rfl

theorem uniform (p : A → Row I) (xs : List A) (d : I) (w : (A → I) → Nat) :
    mass (List.range (space p xs)) (fun i => w (unpack d p xs i).1) =
    mass (ideal d p xs) w := by
  induction xs generalizing w with
  | nil => rfl
  | cons a xs ih =>
    rw [show space p (a::xs) = space p xs * base (p a) by
      rw [Nat.mul_comm];rfl]
    let g := fun i j => w (Tickets.put a (scan d (p a) i).1 (unpack d p xs j).1)
    refine (rectangle _ _ g).trans ?_
    refine Eq.trans (list_congr (fun j _ => ih (fun f => w (Tickets.put a (scan d (p a) j).1 f)))) ?_
    unfold ideal
    rw [Tickets.law,mjoin]
    simp only [mapMass]
    exact scan_law (p a) d (fun x => mass (ideal d p xs) (fun f => w (Tickets.put a x f)))

end Bits46
