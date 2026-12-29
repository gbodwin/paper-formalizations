prelude
import Tape46
namespace Bits46
open JointCover Fabric Host Branch38 Sample
variable {I A X : Type} [DecidableEq A]
    {p : A → Row I} {xs : List A} {d : I} {g : (A → I) → X} {z : X}
    {P : X → Prop} {a k D : Nat}

def sample (d : I) (p : A → Row I) (xs : List A) (g : (A → I) → X) (z : X)
    (t : List (List Bool)) :=
  match trial (space p xs) t with
  | none => z
  | some i => g (unpack d p xs i).1

def real (d : I) (p : A → Row I) (xs : List A) (g : (A → I) → X) (z : X) (k : Nat) :=
  (tapes (bits (space p xs)) k).map (sample d p xs g z)

theorem live (d : I) (p : A → Row I) (xs : List A) (g : (A → I) → X) (z : X) (k : Nat) :
    0 < (real d p xs g z k).length := by
  rw [real,List.length_map,tape_len]
  exact Nat.pow_pos (Nat.pow_pos (by decide))

theorem exact_sample (d : I) (p : A → Row I) (xs : List A) (g : (A → I) → X) (z : X)
    (k : Nat) (w : X → Nat) :
    mass (real d p xs g z k) w =
    scale (space p xs) k * mass ((ideal d p xs).map g) w + rem (space p xs)^k * w z := by
  rw [real,mapMass,mapMass]
  let F := fun o : Option Nat => w (match o with
    | none => z
    | some i => g (unpack d p xs i).1)
  exact (exact_tape _ _ F).trans (congrArg
    (fun u => scale (space p xs) k * u + rem (space p xs)^k * w z)
    (uniform p xs d (fun r => w (g r))))

theorem unit_bound (P : Prop) : Sample.bit P ≤ 1 := by unfold Sample.bit;split <;> decide

theorem loss (limit : D ≤ 2^k) (h : risk ((ideal d p xs).map g) P a D) :
    risk (real d p xs g z k) P (a+1) D := by
  have pos := h.1
  rw [List.length_map,card] at pos
  refine ⟨live ..,?_⟩
  have hh := h.2
  rw [List.length_map,card,count] at hh
  rw [count,exact_sample,Nat.add_mul,Nat.mul_assoc,real,List.length_map,tape_len,
    Nat.mul_add,Nat.mul_one]
  apply Nat.add_le_add
  · apply Nat.le_trans (Nat.mul_le_mul_left _ hh)
    rw [← Nat.mul_assoc]
    apply Nat.mul_le_mul_right
    exact Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_eq (split_size _ _))
  · apply Nat.le_trans _ (half pos k)
    exact Nat.mul_le_mul (Nat.le_trans (Nat.mul_le_mul_left _ (unit_bound _)) (Nat.le_of_eq (Nat.mul_one _))) limit

theorem timed (limit : D ≤ 2^k) (h : risk (Event38.fallback z ((ideal d p xs).map g)) P a D) :
    risk (real d p xs g z k) P (a+1) D := by
  unfold Event38.fallback at h
  split at h
  next he =>
    have hz := List.eq_nil_of_length_eq_zero he
    rw [List.length_map,card] at he
    have hb := h.2
    simp only [count,mcons,mnil,Nat.add_zero,List.length_cons,List.length_nil,Nat.zero_add,Nat.one_mul] at hb
    refine ⟨live ..,?_⟩
    rw [count,exact_sample,hz,mnil,Nat.mul_zero,Nat.zero_add,Nat.mul_assoc,real,
      List.length_map,tape_len,he,rem,Nat.sub_zero]
    exact Nat.mul_le_mul_left _ (Nat.le_trans hb (Nat.le_succ _))
  next => exact loss limit h

omit [DecidableEq A] in
theorem space_width (p : A → Row I) (xs : List A) (b : Nat)
    (bound : ∀ a ∈ xs, base (p a) ≤ 2^b) :
    space p xs ≤ 2^(xs.length*b) := by
  induction xs with
  | nil => simp [space]
  | cons a xs ih =>
    rw [List.length_cons,Nat.succ_mul,Nat.add_comm,Nat.pow_add]
    exact Nat.mul_le_mul (bound _ List.mem_cons_self) (ih fun x hx => bound x (List.mem_cons_of_mem _ hx))

omit [DecidableEq A] in
theorem tape_bound {b : Nat} (bound : ∀ a ∈ xs, base (p a) ≤ 2^b)
    {t : List (List Bool)} (ht : t ∈ tapes (bits (space p xs)) k) :
    t.length = k ∧ mass t List.length ≤ k*(xs.length*b+1) := by
  obtain ⟨h1,h2⟩ := count_bits ht
  rw [h2]
  refine ⟨h1,Nat.mul_le_mul_left _ (Nat.succ_le_succ ?_)⟩
  by_cases h : space p xs = 0
  · simp [h]
  apply Nat.le_of_lt_succ
  apply (Nat.log2_lt h).mpr
  apply Nat.lt_of_le_of_lt (space_width p xs b bound)
  rw [Nat.pow_succ]
  have : 0 < 2^(xs.length*b) := Nat.pow_pos (by decide)
  omega
end Bits46
