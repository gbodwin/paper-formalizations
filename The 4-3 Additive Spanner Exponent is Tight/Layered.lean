import Segments
/-! Appendix, pages 22–24. Both endpoints of an edge use the whole
vertex interval. The first coordinate is zero-based. -/
namespace Layered
open SimpleGraph Segments
variable {N k : ℕ} {I : Type}
structure Free (I : Type) (N k : ℕ) where
  a : I ↪ ℕ
  bounds : ∀ i, 0 < a i ∧ a i ≤ N
  avg : ∀ i (v : Fin k → I), (∑ j, a (v j)) = k*a i → ∀ j, v j = i

abbrev V (N k : ℕ) := Fin ((k+1)*N) × Fin (k+1)
variable (A : Free I N k)

def next (x y : V N k) := y.2.val = x.2.val+1 ∧ ∃ i, y.1.val = x.1.val+A.a i

def graph : SimpleGraph (V N k) where
  Adj x y := next A x y ∨ next A y x
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun _ h ↦ by rcases h with ⟨u,_⟩|⟨u,_⟩ <;> omega⟩

def route (p : Fin N × I) (j : ℕ) : V N k :=
  (⟨p.1.val + min j k * A.a p.2,by
    have h := Nat.mul_le_mul (min_le_right j k) (A.bounds p.2).2
    rw [Nat.succ_mul]
    omega⟩,⟨min j k,by omega⟩)

theorem step (p : Fin N × I) (j : ℕ) (hj : j < k) :
    next A (route A p j) (route A p (j+1)) := by
  refine ⟨?_,p.2,?_⟩ <;> simp [route,min_eq_left hj.le,min_eq_left (Nat.succ_le_of_lt hj),Nat.succ_mul,Nat.add_assoc]

theorem geodesic (p : Fin N × I) : Unique (graph A) (route A p) k := by
  refine ⟨fun i h ↦ .inl (step A p i h),?_⟩
  intro q m adj first last short
  have zero : (q 0).2.val = 0 := by rw [first]; simp [route]
  have fin : (q m).2.val = k := by rw [last]; simp [route]
  have inc (i : ℕ) (hi : i < m) : (q (i+1)).2.val ≤ (q i).2.val+1 := by
    rcases adj i hi with ⟨a,_⟩|⟨a,_⟩ <;> omega
  have up (i : ℕ) (hi : i ≤ m) : (q i).2.val ≤ i := by
    induction i with
    | zero => exact zero.le
    | succ i ih => exact (inc i hi).trans (Nat.succ_le_succ (ih (by omega)))
  have eq : m = k := by have := up m le_rfl; omega
  subst m
  have layer (i : ℕ) (hi : i ≤ k) : (q i).2.val = i := by
    induction hi using Nat.decreasingInduction with
    | self => exact fin
    | of_succ i h ih => have := inc i h; have := up i h.le; omega
  have advance (i : Fin k) : ∃ z, (q (i.val+1)).1.val = (q i).1.val+A.a z := by
    rcases adj i i.isLt with ⟨_,a⟩|⟨a,_⟩
    · exact a
    · have := layer i i.isLt.le
      have := layer (i.val+1) i.isLt
      omega
  choose v hv using advance
  let f (i : ℕ) := (q (i+1)).1.val - (q i).1.val
  have total (j : ℕ) (hj : j ≤ k) :
      (q 0).1.val + ∑ i ∈ Finset.range j, f i = (q j).1.val := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Finset.sum_range_succ,← Nat.add_assoc,ih (by omega)]
      unfold f
      have := hv ⟨j,hj⟩
      simp only at this
      omega
  have same := A.avg p.2 v (by
    have eq : (∑ i, A.a (v i)) = ∑ i : Fin k, f i.val :=
      Finset.sum_congr rfl fun i _ ↦ by simp [f,hv i]
    rw [eq,Fin.sum_univ_eq_sum_range]
    have t := total k le_rfl
    rw [first,last] at t
    simpa [route] using t)
  have pos (i : ℕ) (hi : i ≤ k) : (q i).1.val = p.1.val+i*A.a p.2 := by
    induction i with
    | zero => simp [first,route]
    | succ i ih =>
      rw [hv ⟨i,hi⟩,same]
      simp only [ih (by omega),Nat.succ_mul,Nat.add_assoc]
  refine ⟨rfl,fun i hi ↦ Prod.ext (Fin.ext ?_) (Fin.ext ?_)⟩ <;>
    simp only [route,min_eq_left hi,pos i hi,layer i hi]

theorem disjoint : Function.Injective (@keep (V N k) (Fin N × I) k (route A)) := by
  rintro ⟨p,i⟩ ⟨q,j⟩ e
  have a := step A p i i.isLt
  have b := step A q j j.isLt
  rcases Sym2.eq_iff.mp e with ⟨x,y⟩|⟨x,y⟩
  · have ij : i = j := by
      apply Fin.ext
      simpa [route,min_eq_left i.isLt.le,min_eq_left j.isLt.le] using
        congrArg (fun z : V N k ↦ z.2.val) x
    subst j
    have u := congrArg (fun z : V N k ↦ z.1.val) x
    have t := congrArg (fun z : V N k ↦ z.1.val) y
    simp only [route,min_eq_left i.isLt.le,min_eq_left (Nat.succ_le_of_lt i.isLt),Nat.succ_mul] at u t
    have same := A.a.injective (show A.a p.2 = A.a q.2 by omega)
    rw [same] at u
    exact Prod.ext (Prod.ext (Fin.ext (Nat.add_right_cancel u)) same) rfl
  · simp only at x y
    rw [x,y] at a
    have aa := a.1
    have bb := b.1
    omega

theorem pairs (hk : 0 < k) :
    Function.Injective (fun p ↦ s(route A p 0,route A p k)) :=
  endpoints hk (geodesic A) (disjoint A)
end Layered
