import ReachabilityPreservers.Minimum
namespace ReachabilityPreservers.FM
open Finset
open scoped Classical

variable {I J : Type*} {f g : Expr I} {s t : Finset (Expr I)} {a : ℚ}

/-- f is the pointwise minimum of a nonempty finite family of affine forms. -/
structure Envelope (s : Finset (Expr I)) (f : Expr I) : Prop where
  aff : ∀ r ∈ s, Aff r
  le : ∀ x, ∀ r ∈ s, f x ≤ r x
  hit : ∀ x, ∃ r ∈ s, f x = r x

theorem Envelope.sat (h : Envelope s f) (x) : Sat s x ↔ 0 ≤ f x := by
  obtain ⟨r,m,e⟩ := h.hit x
  exact ⟨fun w => e.symm ▸ w r m,fun u r p => u.trans (h.le x r p)⟩

theorem single (v : Aff f) : Envelope {f} f :=
  ⟨fun _ h => (mem_singleton.mp h).symm ▸ v,
    fun _ _ h => (mem_singleton.mp h).symm ▸ le_rfl,fun _ => ⟨_,mem_singleton_self _,rfl⟩⟩

theorem Envelope.low (v : Envelope s f) (w : Envelope t g) :
    Envelope (s ∪ t) (fun x => min (f x) (g x)) := by
  refine ⟨fun r p => (mem_union.mp p).elim (v.aff _) (w.aff _),?_,?_⟩
  · intro x r p
    exact (mem_union.mp p).elim (fun u => min_le_of_left_le (v.le x r u))
      (fun u => min_le_of_right_le (w.le x r u))
  intro x
  obtain ⟨p,m,y⟩ := v.hit x
  obtain ⟨q,n,z⟩ := w.hit x
  rcases le_total (f x) (g x) with l|l
  · exact ⟨p,mem_union_left _ m,(min_eq_left l).trans y⟩
  exact ⟨q,mem_union_right _ n,(min_eq_right l).trans z⟩

noncomputable def plus (s t : Finset (Expr I)) :=
  (s ×ˢ t).image (fun p => fun x => p.1 x + p.2 x)

theorem Envelope.add (v : Envelope s f) (w : Envelope t g) :
    Envelope (plus s t) (fun x => f x + g x) := by
  constructor
  · intro r m
    obtain ⟨⟨p,q⟩,u,rfl⟩ := mem_image.mp m
    exact (v.aff _ (mem_product.mp u).1).plus (w.aff _ (mem_product.mp u).2)
  · intro x r m
    obtain ⟨⟨p,q⟩,u,rfl⟩ := mem_image.mp m
    exact add_le_add (v.le _ _ (mem_product.mp u).1) (w.le _ _ (mem_product.mp u).2)
  intro x
  obtain ⟨p,m,y⟩ := v.hit x
  obtain ⟨q,n,z⟩ := w.hit x
  exact ⟨_,mem_image_of_mem _ (show (p,q) ∈ s ×ˢ t from mem_product.mpr ⟨m,n⟩),
    congrArg₂ (·+·) y z⟩

theorem Mix.pair (m : Mix (plus s t) a f) :
    ∃ g h, Mix s a g ∧ Mix t a h ∧ ∀ x, f x = g x+h x := by
  induction m with
  | nil => exact ⟨_,_,.nil,.nil,by simp⟩
  | row r u =>
    obtain ⟨⟨p,q⟩,w,rfl⟩ := mem_image.mp u
    exact ⟨_,_,.row p (mem_product.mp w).1,.row q (mem_product.mp w).2,fun _ => rfl⟩
  | add _ _ i j =>
    obtain ⟨_,_,u,v,y⟩ := i
    obtain ⟨_,_,a,b,z⟩ := j
    exact ⟨_,_,.add u a,.add v b,fun x => by simp only [y,z];ring⟩
  | mul c l _ i =>
    obtain ⟨_,_,u,v,y⟩ := i
    exact ⟨_,_,.mul c l u,.mul c l v,fun x => by simp only [y];ring⟩

theorem many (A : Finset J) (r : J → Finset (Expr I)) (b : J → Expr I)
    (ok : ∀ j ∈ A, Envelope (r j) (b j)) :
    ∃ u, Envelope u (fun x => ∑ j ∈ A, b j x) ∧
      ∀ a f, Mix u a f → ∃ l : J → Expr I, (∀ j ∈ A, Mix (r j) a (l j)) ∧
        ∀ x, f x = ∑ j ∈ A, l j x := by
  induction A using Finset.induction_on with
  | empty =>
    simp only [sum_empty]
    exact ⟨_,single (const 0),fun _ _ h => ⟨fun _ _ => 0,by simp,fun x => by
      simpa using h.single x⟩⟩
  | @insert j A n ih =>
    obtain ⟨u,v,w⟩ := ih (fun _ m => ok _ (mem_insert_of_mem m))
    simp only [sum_insert n]
    refine ⟨_,(ok j (mem_insert_self _ _)).add v,fun a f h => ?_⟩
    obtain ⟨g,k,l,d,e⟩ := h.pair
    obtain ⟨p,y,z⟩ := w a k d
    refine ⟨fun i => if i = j then g else p i,?_,?_⟩
    · intro i m
      dsimp only
      split
      next x => subst i;exact l
      next x => exact y _ ((mem_insert.mp m).resolve_left x)
    intro x
    rw [e,z]
    congr 1
    · simp
    exact sum_congr rfl fun i m => by simp [show i ≠ j from fun t => n (t ▸ m)]

theorem Mix.indexed {r : J → Expr I} {A : Finset J} (m : Mix (A.image r) a f) :
    ∃ w : J → ℚ, (∀ j, 0 ≤ w j) ∧ ∀ x, f x = ∑ j ∈ A, w j*r j x := by
  induction m with
  | nil => exact ⟨fun _ => 0,fun _ => le_rfl,by simp⟩
  | row g u =>
    obtain ⟨p,h,rfl⟩ := mem_image.mp u
    exact ⟨fun j => if j = p then 1 else 0,by intro j;dsimp only;split <;> simp,by simp [ite_mul,h]⟩
  | add _ _ i j =>
    obtain ⟨u,l,y⟩ := i
    obtain ⟨v,k,z⟩ := j
    exact ⟨fun i => u i+v i,fun i => add_nonneg (l i) (k i),by simp [y,z,add_mul,sum_add_distrib]⟩
  | mul c l _ i =>
    obtain ⟨u,k,y⟩ := i
    exact ⟨fun i => c*u i,fun i => mul_nonneg l (k i),by simp [y,mul_sum,mul_assoc]⟩

end ReachabilityPreservers.FM
