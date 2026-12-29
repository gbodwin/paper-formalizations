import WeightedAdditive.Twins
open Finset
open scoped Classical
noncomputable section
namespace WA.NearExample
open N
variable {m d k : ℕ}
local notation "I" => Fin (m+1)
local notation "U" => N m d k
local notation "G" => graph m d k
local notation "H" => kept m d k
local notation "M" => (m:ℝ)
local notation "W" => ((m:ℝ)+4)

def left : U → ℝ
 | s | sl _ => 0
 | t | tl _ => M+2
 | v i => i.val+1
 | x i _ => i.val+2
 | c i | e i => W+i.val+2
 | a => W
 | b => W+M+2
 | g _ | l | r => 2*W
 | h i => W+i.val+1
 | z _ => 3*W

def right : U → ℝ
 | t | tl _ => 0
 | s | sl _ => M+2
 | v i => M-i.val+1
 | x i _ => M-i.val+2
 | c i | e i => W+M-i.val+2
 | b => W
 | a => W+M+2
 | g _ | l | r => 2*W
 | h i => W+M-i.val+1
 | z _ => 3*W

def far : U → ℝ
 | s | sl _ => 0
 | t | tl _ => 5*W
 | v i | x i _ => 2*W+i.val+2
 | c i => W+i.val+2
 | e i => 3*W+i.val+2
 | a => W
 | b => 4*W
 | l => 2*W
 | r => 3*W
 | _ => 5*W/2

def central : U → ℝ
 | z _ => 0
 | l | r | g _ => W
 | a | b | c _ | e _ | h _ => 2*W
 | _ => 3*W

def Valid (f : U → ℝ) (u w : U) := f w ≤ f u + cost u w ∧ f u ≤ f w + cost u w

def Good (f : U → ℝ) (F : Ed U) :=
  ∀ u w, s(u,w) ∈ F → f w ≤ f u + (G).w s(u,w)

theorem good {f : U → ℝ} {R : U → U → Prop} (h : ∀ u w, R u w → Valid f u w) :
    Good f (undirected R) := by
  intro u w e
  change f w ≤ f u + cost u w
  rcases mem_undirected.mp e with e|e
  · exact (h _ _ e).1
  rw [sym]
  exact (h _ _ e).2

theorem leftK {u w : U} (q : Keep u w) : Valid left u w := by
  have hm : 0 ≤ M := Nat.cast_nonneg _
  cases q <;> simp only [Valid,cost,left]
  all_goals
    first
    | rename_i i j; have lim := idx i; have nn := Nat.cast_nonneg (α := ℝ) i.val
    | rename_i i; have lim := idx i; have nn := Nat.cast_nonneg (α := ℝ) i.val
    | skip
    constructor <;> linarith

theorem rightK {u w : U} (q : Keep u w) : Valid right u w := by
  have hm : 0 ≤ M := Nat.cast_nonneg _
  cases q <;> simp only [Valid,cost,right]
  all_goals
    first
    | rename_i i j; have lim := idx i; have nn := Nat.cast_nonneg (α := ℝ) i.val
    | rename_i i; have lim := idx i; have nn := Nat.cast_nonneg (α := ℝ) i.val
    | skip
    constructor <;> linarith

theorem farK {u w : U} (q : Keep u w) : Valid far u w := by
  have hm : 0 ≤ M := Nat.cast_nonneg _
  cases q <;> simp only [Valid,cost,far]
  all_goals
    first
    | rename_i i j; have lim := idx i; have nn := Nat.cast_nonneg (α := ℝ) i.val
    | rename_i i; have lim := idx i; have nn := Nat.cast_nonneg (α := ℝ) i.val
    | skip
    constructor <;> linarith

theorem centralK {u w : U} (q : Keep u w) : Valid central u w := by
  have hm : 0 ≤ M := Nat.cast_nonneg _
  cases q <;> simp only [Valid,cost,central]
  all_goals
    first
    | rename_i i j; have lim := idx i; have nn := Nat.cast_nonneg (α := ℝ) i.val
    | rename_i i; have lim := idx i; have nn := Nat.cast_nonneg (α := ℝ) i.val
    | skip
    constructor <;> linarith

theorem leftG : Good left (G).E := by
  apply good
  rintro u w (q|q)
  · exact leftK q
  cases q <;> simp only [Valid,cost,left,Fin.val_zero,Fin.val_last,Nat.cast_zero]
  case step i j eq =>
    have e : (i.val:ℝ) + 1 = j.val := by exact_mod_cast eq
    constructor <;> linarith
  all_goals constructor <;> linarith

theorem rightG : Good right (G).E := by
  apply good
  rintro u w (q|q)
  · exact rightK q
  cases q <;> simp only [Valid,cost,right,Fin.val_zero,Fin.val_last,Nat.cast_zero]
  case step i j eq =>
    have e : (i.val:ℝ) + 1 = j.val := by exact_mod_cast eq
    constructor <;> linarith
  all_goals constructor <;> linarith

theorem centralG : Good central (G).E := by
  apply good
  rintro u w (q|q)
  · exact centralK q
  cases q <;> simp only [Valid,cost,central]
  case step i j eq =>
    have e : (i.val:ℝ) + 1 = j.val := by exact_mod_cast eq
    constructor <;> linarith
  all_goals constructor <;> linarith

theorem farH : Good far H := good (fun _ _ q => farK q)


end WA.NearExample
