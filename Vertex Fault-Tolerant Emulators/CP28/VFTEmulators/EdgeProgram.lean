import VFTEmulators.ScanMachine
import VFTEmulators.DrawGuarantee
namespace VFTEmulators.Fast
open Finset
variable {n t : ℕ}
def prefixQ (x y z : Fin n) : Query n t :=
  .both (.lit (decide (z < y))) (.edge x z)

def keepQ (d : ℕ) (x y : Fin n) : Query n t :=
  .both (.edge x y) (.threshold n d (prefixQ x y))

def wordQ (i : Fin t) (side : Bool) (x : Fin n) : Query n t :=
  .threshold (width n) 1 (fun j => .neg (.test i side j (label x j)))

def hitQ (x y : Fin n) : Query n t :=
  anyQ fun i => .both (wordQ i false x) (wordQ i true y)

def cell (t d : ℕ) (x y : Fin n) : Query n t :=
  .either (.either (keepQ d x y) (keepQ d y x))
    (.both (.lit (decide (x ≠ y))) (.either (hitQ x y) (hitQ y x)))

variable (A : Matrix n) (w : Coins n t) (x y : Fin n) (d : ℕ)
variable {G : Graph (Fin n)}

theorem keep_spec (h : ∀ a b, A a b = true ↔ Adj G a b) :
    (run A w (keepQ d x y)).1 = true ↔ y ∈ row G d x := by
  have eq : (univ.filter fun i => (run A w (prefixQ x y i)).1 = true) =
      prior (nbr G x) y := by
    ext i
    rw [mem_filter]
    simp [run,prefixQ,prior,h,and_comm]
  unfold keepQ
  rw [run]
  simp only [Bool.and_eq_true,below_spec,eq]
  simp [run,row,first,h]

theorem word_spec (i : Fin t) (side : Bool) :
    (run A w (wordQ i side x)).1 = true ↔
      (if side then (w i).2 else (w i).1) = label x := by
  unfold wordQ
  rw [below_spec, Nat.lt_one_iff,card_eq_zero,filter_eq_empty_iff]
  simp [run,funext_iff]

theorem hit_spec :
    (run A w (hitQ x y)).1 = true ↔ ∃ i, w i = code (x,y) := by
  unfold hitQ
  rw [any_spec]
  apply exists_congr
  intro i
  rw [run]
  simp only [Bool.and_eq_true,word_spec,code]
  simp [Prod.ext_iff]

theorem cell_spec (h : ∀ a b, A a b = true ↔ Adj G a b) :
    (run A w (cell t d x y)).1 = true ↔ s(x,y) ∈ result G d w := by
  unfold cell
  simp only [run, Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,
    keep_spec A w _ _ _ h,hit_spec,result,mem_union,core_iff,added_iff]

theorem keep_work :
    (run A w (keepQ d x y)).2 ≤ n*6+6 := by
  have r := below_work A w (prefixQ x y) d 3 (fun _ => le_rfl)
  unfold keepQ
  rw [run]
  change 1 + (run A w (.threshold n d (prefixQ x y))).2 + 1 ≤ _
  omega

theorem word_work (i : Fin t) (side : Bool) :
    (run A w (wordQ i side x)).2 ≤ width n*6+4 :=
  below_work A w _ 1 3 (fun _ => le_rfl)

theorem hit_work :
    (run A w (hitQ x y)).2 ≤ t*(12*width n+12)+5 := by
  apply any_work A w _ (12*width n + 9)
  intro i
  rw [run]
  have h := word_work A w x i false
  have g := word_work A w y i true
  omega

def cellLimit (n t : ℕ) := 12*n+2*t*(12*width n+12)+27

theorem cell_work :
    (run A w (cell t d x y)).2 ≤ cellLimit n t := by
  have a := keep_work A w x y d
  have b := keep_work A w y x d
  have c := hit_work A w x y
  have e := hit_work A w y x
  simp only [cell,run,cellLimit,mul_assoc]
  omega
end VFTEmulators.Fast
