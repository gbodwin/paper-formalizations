import Cost.Borrow
namespace Directed.Serial
open Finset Difference
variable {N : Type} [Fintype N] [LinearOrder N] {K W : ℕ} {x y : Word}

def least : List Word → Word × ℕ
 | [] => ([],0)
 | a::t =>
   if t.isEmpty then (a,0)
   else
     let q := least t
     let s := subtract a q.1 false
     (if s.2.1 then a else q.1,s.2.2+q.2)

theorem least_spec {l : List Word} (nz : l ≠ []) (h : ∀ u ∈ l, List.length u = W) :
    (least l).1 ∈ l ∧ (∀ u ∈ l, value (least l).1 ≤ value u) ∧ (least l).2 ≤ l.length*(7*W) := by
  induction l with
  | nil => contradiction
  | cons a l ih =>
    by_cases n : l = []
    · subst l; simp [least]
    obtain ⟨m,b,e⟩ := ih n (fun u z => h u (by simp [z]))
    have ha := h a (by simp)
    obtain ⟨_,r,_,c⟩ := cmp_spec (ha.trans (h _ (List.mem_cons_of_mem _ m)).symm)
    simp only [least,List.isEmpty_iff,n,↓reduceIte,List.length_cons,Nat.succ_mul l.length,c,ha]
    refine ⟨?_,?_,by omega⟩
    · split
      · exact List.mem_cons_self ..
      exact List.mem_cons_of_mem _ m
    intro u hu
    rcases List.mem_cons.mp hu with rfl|t
    · split
      · exact le_rfl
      exact le_of_not_gt (r.not.mp (by assumption))
    split
    · exact (r.mp (by assumption)).le.trans (b u t)
    exact b u t

def slack (c : N → N → ℚ) (d : N → ℚ) (i j : N) := d i+c i j-d j
def Stored (K W : ℕ) (c : N → N → ℚ) (d : N → ℚ) (A : N → N → Word) : Prop :=
  ∀ i j, (A i j).length = W ∧ (value (A i j):ℚ) = slack c d i j * K

variable {A : N → N → Word} {c : N → N → ℚ} {d : N → ℚ}
def frontier (A : N → N → Word) (S : Finset N) :=
  (S.sort (· ≤ ·) ×ˢ (univ \ S).sort (· ≤ ·)).map (fun e => A e.1 e.2)
def gap (A : N → N → Word) (S : Finset N) := least (frontier A S)

theorem frontier_spec (S : Finset N) (u : Word) :
    u ∈ frontier A S ↔ ∃ i ∈ S, ∃ j ∉ S, A i j = u := by
  simp [frontier]; grind

theorem gap_spec (s : Stored K W c d A) (S : Finset N) {a b : N} (aa : a ∈ S) (bb : b ∉ S) :
    (gap A S).1.length = W ∧ (value (gap A S).1:ℚ) = delta c d S*K ∧
    (gap A S).2 ≤ (Fintype.card N)^2*(7*W) := by
  have ne : frontier A S ≠ [] := List.ne_nil_of_mem ((frontier_spec ..).mpr ⟨a,aa,b,bb,rfl⟩)
  have len (u) (h : u ∈ frontier A S) : u.length = W := by
    obtain ⟨i,_,j,_,rfl⟩ := (frontier_spec ..).mp h
    exact (s i j).1
  obtain ⟨mem,small,cost⟩ := least_spec ne len
  refine ⟨len _ mem,?_,cost.trans (Nat.mul_le_mul_right _ ?_)⟩
  · have ins (i j) (u : i ∈ S) (v : j ∉ S) : slack c d i j ∈ cross c d S :=
      mem_image.mpr ⟨(i,j),mem_product.mpr ⟨u,mem_sdiff.mpr ⟨mem_univ _,v⟩⟩,rfl⟩
    have live : (cross c d S).Nonempty := ⟨_,ins a b aa bb⟩
    have eq : delta c d S = (cross c d S).min' live := dite_eq_left live
    rw [eq]
    apply le_antisymm
    · obtain ⟨⟨i,j⟩,m,p⟩ := mem_image.mp (min'_mem _ live)
      obtain ⟨u,v⟩ := mem_product.mp m
      have l := small (A i j) ((frontier_spec ..).mpr ⟨i,u,j,(mem_sdiff.mp v).2,rfl⟩)
      rw [← p,← show (value (A i j):ℚ) = (d i+c i j-d j)*K from (s i j).2]
      exact_mod_cast l
    obtain ⟨i,hi,j,hj,e⟩ := (frontier_spec ..).mp mem
    rw [gap,← e,(s i j).2]
    exact mul_le_mul_of_nonneg_right (min'_le _ _ (ins i j hi hj)) (by positivity)
  simp only [frontier,List.length_map,List.length_product,length_sort,sq]
  exact Nat.mul_le_mul (card_le_univ _) (card_le_univ _)
end Directed.Serial
