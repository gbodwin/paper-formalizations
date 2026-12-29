import Ram.Scan
namespace Directed.Ram
variable {X : Type} [LinearOrder X]
def push (x : X) : List X → Paid (List X)
 | [] => ([x],4)
 | a::l =>
   if x=a then (a::l,4)
   else if x<a then (x::a::l,7)
   else let z := push x l; (a::z.1,z.2+9)

theorem push_spec (x : X) (l : List X) :
    (∀ y, y ∈ (push x l).1 ↔ y=x ∨ y ∈ l) ∧
    (l.Pairwise (· < ·) → (push x l).1.Pairwise (· < ·)) ∧
    (push x l).1.length ≤ l.length+1 ∧ (push x l).2 ≤ 4+l.length*9 := by
  induction l with
  | nil => simp [push]
  | cons a l ih =>
    rw [push]
    split
    next e => simp [e]
    next e =>
      split
      next h =>
        refine ⟨by simp,fun t => List.pairwise_cons.mpr ⟨?_,t⟩,by simp,?_⟩
        · intro b m
          rcases List.mem_cons.mp m with rfl|k
          · exact h
          exact h.trans ((List.pairwise_cons.mp t).1 _ k)
        simp only [List.length_cons]; omega
      next h =>
        refine ⟨by simp [ih.1,or_left_comm],fun t => ?_,?_,?_⟩
        · obtain ⟨r,b⟩ := List.pairwise_cons.mp t
          apply List.pairwise_cons.mpr
          refine ⟨fun i m => ?_,ih.2.1 b⟩
          rcases (ih.1 i).mp m with rfl|z
          · exact lt_of_le_of_ne (le_of_not_gt h) (Ne.symm e)
          exact r i z
        · exact Nat.succ_le_succ ih.2.2.1
        have := ih.2.2.2
        simp only [List.length_cons]; omega

def sift : List X → Paid (List X)
 | [] => ([],1)
 | x::l =>
    let t := sift l
    let r := push x t.1
    (r.1,t.2+r.2+4)
def sortFee (n : ℕ) := 1+n*(8+n*9)
theorem sift_spec (l : List X) :
    (sift l).1 = l.toFinset.sort (· ≤ ·) ∧ (sift l).2 ≤ sortFee l.length := by
  induction l with
  | nil => simp [sift,sortFee]
  | cons x l ih =>
    obtain ⟨m,p,_,q⟩ := push_spec x (sift l).1
    have r := ih.2
    rw [sift]
    constructor
    · apply List.SortedLT.eq_of_mem_iff (List.sortedLT_iff_pairwise.mpr (p (by rw [ih.1]; exact l.toFinset.sortedLT_sort.pairwise)))
        (Finset.sortedLT_sort _)
      intro a
      rw [m a]
      simp only [ih.1,Finset.mem_sort,List.mem_toFinset,List.mem_cons]
    have h : (sift l).1.length ≤ l.length := by
      rw [ih.1,Finset.length_sort]; exact List.toFinset_card_le _
    dsimp only
    unfold sortFee at *
    rw [List.length_cons,Nat.succ_mul]
    have b := Nat.mul_le_mul_left l.length (show 8+l.length*9 ≤ 8+(l.length+1)*9 by omega)
    omega

theorem sort_le {l : List X} {n : ℕ} (h : l.length ≤ n) : (sift l).2 ≤ sortFee n :=
  (sift_spec l).2.trans (by unfold sortFee; gcongr)
end Directed.Ram
