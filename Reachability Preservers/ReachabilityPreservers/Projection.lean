import ReachabilityPreservers.Eliminate
namespace ReachabilityPreservers.FM
open Finset
open scoped Classical
variable {I : Type*}

abbrev Row (I : Type*) := ℚ × Expr I

def Holds (S : Finset (Row I)) (t : ℚ) (x : I → ℚ) :=
  ∀ r ∈ S, 0 ≤ r.1*t + r.2 x

def Track (s : Finset (Expr I)) (obj : Expr I) (r : Row I) :=
  0 ≤ r.1 ∧ Aff r.2 ∧ ∃ m, Mix s m (fun x => r.2 x + r.1*obj x)

def Good (s : Finset (Expr I)) (obj : Expr I) (W : Finset I) (S : Finset (Row I)) :=
  ∀ r ∈ S, Track s obj r ∧ Uses W r.2

noncomputable def slope (i : I) (r : Row I) := r.2 (shift 0 i 1) - r.2 0

theorem line {r : Row I} (a : Aff r.2) (i : I) (x : I → ℚ) (c : ℚ) :
    r.2 (shift x i c) = r.2 x + slope i r*c := by
  obtain ⟨b,h⟩ := a.line i
  rw [slope,h,h];ring

noncomputable def combine (i : I) (r q : Row I) : Row I :=
  (-slope i q*r.1 + slope i r*q.1,fun x => -slope i q*r.2 x + slope i r*q.2 x)

noncomputable def project (i : I) (S : Finset (Row I)) :=
  (S.filter fun r => slope i r = 0) ∪
  ((S.filter fun r => 0 < slope i r) ×ˢ (S.filter fun q => slope i q < 0)).image
    (fun p => combine i p.1 p.2)

variable {s : Finset (Expr I)} {obj : Expr I} {W : Finset I} {S : Finset (Row I)}
  {i : I} {t : ℚ}

theorem forget {f : Expr I} (h : Uses (insert i W) f)
    (e : ∀ x c, f (shift x i c) = f x) : Uses W f := by
  intro x y m
  rw [← e x (y i-x i)]
  apply h
  intro j u
  by_cases b : j = i
  · simp [shift,b]
  exact (show shift x i (y i-x i) j = x j by simp [shift,b]).trans
    (m _ ((mem_insert.mp u).resolve_left b))

theorem smaller (h : Good s obj (insert i W) S) : Good s obj W (project i S) := by
  intro p m
  rcases mem_union.mp m with a|a
  · obtain ⟨u,b⟩ := mem_filter.mp a
    obtain ⟨k,l⟩ := h _ u
    exact ⟨k,forget l (fun x c => by rw [line k.2.1,b,zero_mul,add_zero])⟩
  obtain ⟨⟨r,q⟩,b,rfl⟩ := mem_image.mp a
  obtain ⟨v,w⟩ := mem_product.mp b
  obtain ⟨v,l⟩ := mem_filter.mp v
  obtain ⟨w,u⟩ := mem_filter.mp w
  change 0 < slope i r at l
  change slope i q < 0 at u
  obtain ⟨⟨ar,fr,cr,mr⟩,dr⟩ := h r v
  obtain ⟨⟨aq,fq,cq,mq⟩,dq⟩ := h q w
  have n := neg_nonneg.mpr u.le
  change Track s obj (combine i r q) ∧ Uses W (combine i r q).2
  refine ⟨⟨add_nonneg (mul_nonneg n ar) (mul_nonneg l.le aq),
    (fr.times _).plus (fq.times _),?_⟩,?_⟩
  · have m := Mix.add (mr.mul _ n) (mq.mul _ l.le)
    refine ⟨-slope i q*cr+slope i r*cq,?_⟩
    convert m using 1
    funext x
    simp only [combine]
    ring
  apply forget (i := i)
  · intro x y k
    simp only [combine,dr x y k,dq x y k]
  intro x c
  simp only [combine,line fr,line fq]
  ring

theorem between {J : Type*} (D : Finset J) (b a : J → ℚ)
    (z : ∀ j ∈ D, a j = 0 → 0 ≤ b j)
    (l : ∀ j ∈ D, ∀ k ∈ D, 0 < a j → a k < 0 → 0 ≤ -a k*b j + a j*b k) :
    ∃ c : ℚ, ∀ j ∈ D, 0 ≤ b j + a j*c := by
  let f := fun j => -b j / a j
  have eq (j) (h : a j ≠ 0) : a j*f j = -b j := by unfold f;field_simp
  by_cases m : (D.filter fun j => 0 < a j).Nonempty
  · obtain ⟨j,y,w⟩ := exists_max_image _ f m
    obtain ⟨p,r⟩ := mem_filter.mp y
    refine ⟨f j,fun k q => ?_⟩
    rcases lt_trichotomy (a k) 0 with u|u|u
    · apply nonneg_of_mul_nonneg_right _ r
      linarith only [l j p k q r u,congrArg (a k*·) (eq j r.ne')]
    · rw [u,zero_mul,add_zero];exact z k q u
    linarith only [mul_le_mul_of_nonneg_left (w k (mem_filter.mpr ⟨q,u⟩)) u.le,eq k u.ne']
  by_cases n : (D.filter fun j => a j < 0).Nonempty
  · obtain ⟨j,_,w⟩ := exists_min_image _ f n
    refine ⟨f j,fun k q => ?_⟩
    rcases lt_trichotomy (a k) 0 with u|u|u
    · linarith only [mul_le_mul_of_nonpos_left (w k (mem_filter.mpr ⟨q,u⟩)) u.le,eq k u.ne]
    · rw [u,zero_mul,add_zero];exact z k q u
    exact (m ⟨k,mem_filter.mpr ⟨q,u⟩⟩).elim
  refine ⟨0,fun j p => ?_⟩
  rw [mul_zero,add_zero]
  exact z j p (le_antisymm (not_lt.mp fun u => m ⟨j,mem_filter.mpr ⟨p,u⟩⟩)
    (not_lt.mp fun u => n ⟨j,mem_filter.mpr ⟨p,u⟩⟩))

theorem lift (h : Good s obj (insert i W) S) {x : I → ℚ} (a : Holds (project i S) t x) :
    ∃ y, Holds S t y := by
  have step := between S (fun r => r.1*t+r.2 x) (slope i)
    (fun j p u => a _ (mem_union_left _ (mem_filter.mpr ⟨p,u⟩))) (by
      intro j p k q r l
      have y := a (combine i j k) (mem_union_right _ (mem_image.mpr
        ⟨(j,k),mem_product.mpr ⟨mem_filter.mpr ⟨p,r⟩,mem_filter.mpr ⟨q,l⟩⟩,rfl⟩))
      simp only [combine] at y
      linarith)
  obtain ⟨c,m⟩ := step
  exact ⟨shift x i c,fun r p => by rw [line (h r p).1.2.1,← add_assoc];exact m r p⟩

theorem eliminate (h : Good s obj W S) :
    ∃ R, Good s obj ∅ R ∧ ∀ t, (∃ x, Holds R t x) → ∃ y, Holds S t y := by
  induction W using Finset.induction_on generalizing S with
  | empty => exact ⟨S,h,fun _ x => x⟩
  | @insert i W _ ih =>
    obtain ⟨R,u,v⟩ := ih (smaller h)
    refine ⟨R,u,fun t m => ?_⟩
    obtain ⟨x,y⟩ := v t m
    exact lift h y
end ReachabilityPreservers.FM
