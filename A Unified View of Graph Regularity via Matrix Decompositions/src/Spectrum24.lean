import Cube24
noncomputable section
open scoped Classical
open Finset Greedy
namespace Walsh
variable {I : Type} [Fintype I] (C : Cube I)

def baseL : Lab I := ((C.z,C.z),false)
def hot : Finset (Idx I) := univ ×ˢ {baseL C}
def coef (p : Idx I) : ℝ := -(3/2)*(
  (if p.2.1.2=C.z then C.W.f p.2.1.1 p.1 else 0) +
  (if p.2.1.1=C.z then C.W.f p.2.1.2 p.1 * (if p.2.2 then -1 else 1) else 0))
def amp (p : Idx I) := |coef C p|
def R := orient (U C) (fun p => if coef C p < 0 then -1 else 1)
  (by intro p;split <;> simp [Sign])
theorem high (i : I) : coef C (i,baseL C) = -3 := by norm_num [coef,baseL,C.zero]
theorem high_amp (p : Idx I) (hp : p ∈ hot C) : amp C p = 3 := by
  obtain ⟨i,h⟩ := p
  simp [hot] at hp
  rw [← hp,amp,high]; norm_num

theorem low (p : Idx I) (hp : p ∉ hot C) : |amp C p| ≤ 3/2 := by
  obtain ⟨i,⟨j,k⟩,b⟩ := p
  simp [hot,baseL] at hp
  by_cases x : j=C.z
  · subst j
    by_cases y : k=C.z
    · subst k;cases b <;> norm_num [amp,coef,C.zero] at *
    · rcases C.W.bit k i with e|e <;> cases b <;> norm_num [amp,coef,y,e]
  · rcases C.W.bit j i with e|e <;> by_cases y : k=C.z <;> norm_num [amp,coef,x,y,e]
theorem cold (i j : I) (hj : j ≠ C.z) :
    (i,((j,C.z),false)) ∉ hot C ∧ amp C (i,((j,C.z),false)) = 3/2 := by
  rcases C.W.bit j i with e|e <;> norm_num [hot,baseL,amp,coef,hj,Ne.symm hj,e]

def pick (x y : Lab I) := if x.2=y.2 then C.add x.1.1 y.1.1 else C.add x.1.2 y.1.2

theorem axes (g h : Lab I → ℝ) :
    (∑ t : Lab I, ((if t.1.2=C.z then g t else 0) + (if t.1.1=C.z then h t else 0))) =
      ∑ j : I, (g ((j,C.z),true)+g ((j,C.z),false)+h ((C.z,j),true)+h ((C.z,j),false)) := by
  rw [sum_add_distrib]
  simp only [Fintype.sum_prod_type,Fintype.sum_bool,sum_add_distrib]
  simp
  rw [sum_comm, sum_comm (f:=fun i j : I => if i=C.z then h ((i,j),false) else 0)]
  simp
  ring

theorem spectrum (i : I) (x y : Lab I) :
    ∑ t, coef C (i,t) * (table C).f t x * (table C).f t y =
      -3*(if i = pick C x y then (Fintype.card I:ℝ) else 0) := by
  let g := fun (t : Lab I) => -(3/2)*C.W.f t.1.1 i*(table C).f t x*(table C).f t y
  let h := fun (t : Lab I) => -(3/2)*(C.W.f t.1.2 i*(if t.2 then -1 else 1))*(table C).f t x*(table C).f t y
  refine Eq.trans ?_ ((axes C g h).trans ?_)
  · apply sum_congr rfl
    intro t _
    simp only [coef,g,h]
    split <;> split <;> ring
  obtain ⟨⟨u,v⟩,b⟩ := x
  obtain ⟨⟨w,l⟩,c⟩ := y
  cases b <;> cases c <;> simp only [pick,Bool.false_eq_true,ite_true,ite_false,reduceCtorEq] <;>
    rw [← delta, mul_sum] <;> apply sum_congr rfl <;> intro j _ <;>
    simp [g,h,table,prodSys,kr,two,C.zero] <;> ring
end Walsh
