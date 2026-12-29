import ReachabilityPreservers.Certified

namespace ReachabilityPreservers.FM
open Finset
open scoped Classical
abbrev Expr (I : Type*) := (I → ℚ) → ℚ
variable {I : Type*} {f g : Expr I}

noncomputable def shift (x : I → ℚ) (i : I) (r : ℚ) : I → ℚ :=
  fun j => if j = i then x j + r else x j

def Uses (s : Finset I) (f : Expr I) :=
  ∀ x y : I → ℚ, (∀ j ∈ s, x j = y j) → f x = f y

structure Aff (f : Expr I) : Prop where
  finite : ∃ s, Uses s f
  line : ∀ i, ∃ c, ∀ x r, f (shift x i r) = f x + c*r

theorem const (b : ℚ) : Aff (fun _ : I → ℚ => b) :=
  ⟨⟨∅,fun _ _ _ => rfl⟩,fun _ => ⟨0,by simp⟩⟩

theorem coord (i : I) : Aff (fun x : I → ℚ => x i) := by
  refine ⟨⟨{i},fun _ _ h => h i (mem_singleton_self _)⟩,fun j => ⟨if i=j then 1 else 0,?_⟩⟩
  intro x r
  by_cases e : i = j <;> simp [shift,e]

theorem Aff.plus (a : Aff f) (b : Aff g) : Aff (fun x => f x + g x) := by
  obtain ⟨s,u⟩ := a.finite
  obtain ⟨t,v⟩ := b.finite
  refine ⟨⟨s ∪ t,fun x y h => congrArg₂ (·+·)
    (u x y fun _ m => h _ (mem_union_left _ m)) (v x y fun _ m => h _ (mem_union_right _ m))⟩,?_⟩
  intro i
  obtain ⟨c,h⟩ := a.line i
  obtain ⟨d,l⟩ := b.line i
  exact ⟨c+d,fun x r => by rw [h,l];ring⟩

theorem Aff.times (a : Aff f) (b : ℚ) : Aff (fun x => b*f x) := by
  obtain ⟨s,u⟩ := a.finite
  refine ⟨⟨s,fun x y h => congrArg (b*·) (u x y h)⟩,?_⟩
  intro i
  obtain ⟨c,h⟩ := a.line i
  exact ⟨b*c,fun x r => by rw [h];ring⟩

theorem Aff.sub (a : Aff f) (b : Aff g) : Aff (fun x => f x - g x) := by
  simpa only [neg_one_mul,sub_eq_add_neg] using a.plus (b.times (-1))

theorem sigma {J : Type*} (s : Finset J) (f : J → Expr I) (a : ∀ j ∈ s, Aff (f j)) :
    Aff (fun x => ∑ j ∈ s, f j x) := by
  induction s using Finset.induction_on with
  | empty => simp only [sum_empty]; exact const _
  | @insert j s n ih =>
    simp only [sum_insert n]
    exact (a j (mem_insert_self _ _)).plus (ih fun _ m => a _ (mem_insert_of_mem m))

/-- A proof that the row is a conic combination with the indicated mass. -/
inductive Mix (s : Finset (Expr I)) : ℚ → Expr I → Prop where
  | nil : Mix s 0 (fun _ => 0)
  | row (f : Expr I) (m : f ∈ s) : Mix s 1 f
  | add {a b : ℚ} {f g : Expr I} : Mix s a f → Mix s b g → Mix s (a+b) (fun x => f x+g x)
  | mul {a : ℚ} {f : Expr I} (c : ℚ) : 0 ≤ c → Mix s a f → Mix s (c*a) (fun x => c*f x)

variable {s t : Finset (Expr I)} {a : ℚ}

theorem Mix.nn (m : Mix s a f) : 0 ≤ a := by
  induction m with
  | nil => exact le_rfl
  | row => exact zero_le_one
  | add _ _ i j => exact add_nonneg i j
  | mul _ h _ i => exact mul_nonneg h i

theorem Mix.nonneg (m : Mix s a f) (x : I → ℚ) (h : ∀ r ∈ s, 0 ≤ r x) : 0 ≤ f x := by
  induction m with
  | nil => exact le_rfl
  | row _ u => exact h _ u
  | add _ _ i j => exact add_nonneg i j
  | mul _ u _ i => exact mul_nonneg u i

theorem Mix.split (m : Mix (s ∪ t) a f) :
    ∃ b c g h, Mix s b g ∧ Mix t c h ∧ a=b+c ∧ ∀ x, f x = g x+h x := by
  induction m with
  | nil => exact ⟨_,_,_,_,.nil,.nil,by simp,by simp⟩
  | row r u =>
    rcases mem_union.mp u with l|l
    · exact ⟨_,_,_,_,.row _ l,.nil,by simp,by simp⟩
    exact ⟨_,_,_,_,.nil,.row _ l,by simp,by simp⟩
  | add _ _ i j =>
    obtain ⟨_,_,_,_,u,v,rfl,y⟩ := i
    obtain ⟨_,_,_,_,a,b,rfl,z⟩ := j
    exact ⟨_,_,_,_,.add u a,.add v b,by ring,fun x => by simp only [y,z];ring⟩
  | mul c l _ i =>
    obtain ⟨_,_,_,_,u,v,rfl,y⟩ := i
    exact ⟨_,_,_,_,.mul c l u,.mul c l v,by ring,fun x => by simp only [y];ring⟩

theorem Mix.single (m : Mix {g} a f) (x : I → ℚ) : f x = a*g x := by
  induction m with
  | nil => simp
  | row _ u => simp [mem_singleton.mp u]
  | add _ _ i j => simp only [i,j,add_mul]
  | mul _ _ _ i => simp only [i,mul_assoc]

end ReachabilityPreservers.FM
