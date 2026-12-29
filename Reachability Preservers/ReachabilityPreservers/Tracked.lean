import ReachabilityPreservers.Pivot
namespace ReachabilityPreservers.Run
open FM
variable {I A : Type*} [DecidableEq I]

structure Problem (I A : Type*) where
  keys : List I
  dom : List (Expr I)
  labs : List A
  row : A → Expr I
  cost : Expr I

namespace Problem
variable (P : Problem I A)
def domOK (y) := ∀ f ∈ P.dom, 0 ≤ f y
def feasible (y) := P.domOK y ∧ ∀ a ∈ P.labs, 0 ≤ P.row a y

def start : List (Row I A) :=
  ⟨1,fun x => -P.cost x,fun _ => 0⟩ ::
  (P.dom.map fun b => ⟨0,b,fun _ => 0⟩) ++
  (P.labs.map fun a => ⟨0,P.row a,fun f => f a⟩)

def localAff (f : Expr I) := Aff f ∧ Uses P.keys.toFinset f
structure Ready : Prop where
  dom : ∀ f ∈ P.dom, P.localAff f
  lab : ∀ a ∈ P.labs, P.localAff (P.row a)
  cost : P.localAff P.cost
  yes : ∃ y, P.feasible y
  nn : ∀ y, P.domOK y → 0 ≤ P.cost y

structure Sound (K : List I) (r : Row I A) : Prop where
  t : 0 ≤ r.t
  aff : Aff r.b
  keys : Uses K.toFinset r.b
  lin : Lin P.labs r.z
  bound : ∀ y, P.domOK y → r.z (fun a => P.row a y) ≤ r.b y + r.t*P.cost y

variable {P} {K : List I} {S : List (Row I A)} {i : I}
theorem initial (p : P.Ready) : ∀ r ∈ P.start, P.Sound P.keys r := by
  intro r m
  simp only [start,List.mem_append,List.mem_cons,List.mem_map] at m
  rcases m with (rfl|⟨f,u,rfl⟩)|⟨a,u,rfl⟩
  · refine ⟨zero_le_one,?_,fun x y h => congrArg Neg.neg (p.cost.2 x y h),.zero,?_⟩
    · simpa using p.cost.1.times (-1)
    simp
  · exact ⟨le_rfl,(p.dom f u).1,(p.dom f u).2,.zero,fun y h => by simpa using h f u⟩
  exact ⟨le_rfl,(p.lab a u).1,(p.lab a u).2,.atom a u,by simp⟩

omit [DecidableEq I] in
theorem init_ok {x : I → ℚ} {t : ℚ} (h : holds P.start t x) :
    P.feasible x ∧ P.cost x ≤ t := by
  simp only [holds,start,List.forall_mem_cons,List.forall_mem_append,List.forall_mem_map,
    slack,zero_mul,one_mul,zero_add,← sub_eq_add_neg,sub_nonneg] at h
  exact ⟨⟨h.1.2,h.2⟩,h.1.1⟩

theorem dropKey {W : Finset I} {f : Expr I} (h : Uses (insert i W) f)
    (e : ∀ x c, f (shift x i c) = f x) : Uses W f := by
  intro x y m
  rw [← e x (y i-x i)]
  apply h
  intro j u
  by_cases b : j = i
  · simp [shift,b]
  exact (show shift x i (y i-x i) j = x j by simp [shift,b]).trans
    (m _ ((Finset.mem_insert.mp u).resolve_left b))

theorem reduce (h : ∀ r ∈ S, P.Sound (i::K) r) :
    ∀ r ∈ project i S, P.Sound K r := by
  intro r m
  rcases List.mem_append.mp m with e|e
  · obtain ⟨u,v⟩ := List.mem_filter.mp e
    have a := h _ u
    have g := a.keys
    rw [List.toFinset_cons] at g
    refine ⟨a.t,a.aff,dropKey g ?_,a.lin,a.bound⟩
    intro x c
    have w : move x i c = shift x i c := by
      funext j; by_cases f : j = i <;> simp [move,shift,f]
    rw [← w,line a.aff,of_decide_eq_true v,zero_mul,add_zero]
  obtain ⟨s,v,u⟩ := List.mem_flatMap.mp e
  obtain ⟨q,w,rfl⟩ := List.mem_map.mp u
  obtain ⟨b,f⟩ := positive.mp v
  obtain ⟨d,g⟩ := negative.mp w
  have l := h s b
  have j := h q d
  have n := neg_nonneg.mpr g.le
  refine ⟨add_nonneg (mul_nonneg n l.t) (mul_nonneg f.le j.t),
    (l.aff.times _).plus (j.aff.times _),?_,
    .plus (.scale _ n l.lin) (.scale _ f.le j.lin),?_⟩
  · have k : Uses (insert i K.toFinset) (combine i s q).b := by
      rw [← List.toFinset_cons]
      intro x y e
      simp only [combine,l.keys x y e,j.keys x y e]
    refine dropKey k ?_
    intro x c
    have z : move x i c = shift x i c := by
      funext t; by_cases a : t = i <;> simp [move,shift,a]
    rw [← z]
    simp only [combine,line l.aff,line j.aff]
    ring
  intro y a
  simp only [combine]
  linarith only [mul_le_mul_of_nonneg_left (l.bound y a) n,
    mul_le_mul_of_nonneg_left (j.bound y a) f.le]
end Problem
end ReachabilityPreservers.Run
