import ReachabilityPreservers.ProduceFlow
namespace ReachabilityPreservers.MDGC
open FM Run Finset
variable {V : Type*}

def cuts : Tree V → List Rates
  | .nil | .leaf _ => [0]
  | .gate _ _ t => (cuts t).map fun k => combineRates 0 k 0
  | .fork l r => 0 :: ((cuts l).product (cuts r)).map fun p => combineRates 1 p.1 p.2

@[simp] theorem clip0 : clip 0 = 0 := by simp [clip]
@[simp] theorem clip1 : clip 1 = 1 := by simp [clip]

variable [LinearOrder V]

theorem cut_hit (g : Label V) (t : Tree V) (p : ℚ) :
    ∃ k ∈ cuts t, support g k p t = load g p t := by
  induction t generalizing p with
  | nil | leaf => exact ⟨0,List.mem_cons_self,rfl⟩
  | gate E q t i =>
    obtain ⟨k,m,b⟩ := i q
    refine ⟨_,List.mem_map.mpr ⟨k,m,rfl⟩,?_⟩
    simpa [support,load] using b
  | fork l r i j =>
    rw [load]
    rcases le_total p (load g p l + load g p r) with a|a
    · exact ⟨0,List.mem_cons_self,by simp [support,min_eq_left a]⟩
    obtain ⟨u,m,b⟩ := i p
    obtain ⟨v,n,c⟩ := j p
    refine ⟨combineRates 1 u v,List.mem_cons_of_mem _ (List.mem_map.mpr
      ⟨(u,v),List.mem_product.mpr ⟨m,n⟩,rfl⟩),?_⟩
    simp [support,b,c,min_eq_right a]

theorem load_le (g : Label V) (t : Tree V) (k : Rates) (p : ℚ) :
    load g p t ≤ support g k p t := by
  induction t generalizing k p with
  | nil | leaf => exact le_rfl
  | gate E q t i => exact i _ _
  | fork l r i j =>
    rw [load,support]
    have b := (min_le_right p _).trans (add_le_add (i (descend k false) p) (j (descend k true) p))
    have e := mul_le_mul_of_nonneg_left b (clips (k [])).1
    have f := mul_le_mul_of_nonneg_left (min_le_left p (load g p l + load g p r))
      (sub_nonneg.mpr (clips (k [])).2)
    linarith

omit [LinearOrder V] in
theorem cuts_fill (t : Tree V) (x : Rates) (a : Addr) :
    cuts (fill x a t) = cuts t := by
  induction t generalizing a <;> simp [fill,cuts, *]

theorem affine_support (t : Tree V) (a : Addr) (g : Label V) (k : Rates)
    {p : Expr Addr} (h : Aff p) :
    Aff (fun x => support g k (p x) (fill x a t)) := by
  induction t generalizing a k p with
  | nil => exact const 0
  | leaf u =>
    by_cases e : g=u <;> simp only [fill,support,e,↓reduceIte]
    · exact h
    exact const _
  | gate E q t i => exact i _ _ (coord _)
  | fork l r i j =>
    simp only [fill,support]
    exact (h.times _).plus (((i _ _ h).plus (j _ _ h)).times _)

abbrev CutPlan (V : Type*) := V × V → Bool × Rates

def choices (t : Tree V) : List (V × V) → List (CutPlan V)
  | [] => [fun _ => (false,0)]
  | p::s => (([false,true].product (cuts t)).product (choices t s)).map
      fun b i => if i = p then b.1 else b.2 i

theorem covers (t : Tree V) (s : List (V × V)) (h : CutPlan V)
    (m : ∀ p ∈ s, (h p).2 ∈ cuts t) :
    ∃ b ∈ choices t s, ∀ p ∈ s, b p = h p := by
  induction s with
  | nil => exact ⟨_,List.mem_cons_self,by simp⟩
  | cons p s i =>
    obtain ⟨b,u,v⟩ := i fun q n => m q (List.mem_cons_of_mem _ n)
    have e : (h p).1 ∈ [false,true] := by cases (h p).1 <;> simp
    have w : h p ∈ [false,true].product (cuts t) :=
      Network.prodmem.mpr ⟨e,m p List.mem_cons_self⟩
    refine ⟨_,List.mem_map.mpr ⟨(h p,b),List.mem_product.mpr ⟨w,u⟩,rfl⟩,?_⟩
    intro q l
    by_cases f : q = p
    · simp [f]
    simp [f,v _ ((List.mem_cons.mp l).resolve_left f)]
end ReachabilityPreservers.MDGC
