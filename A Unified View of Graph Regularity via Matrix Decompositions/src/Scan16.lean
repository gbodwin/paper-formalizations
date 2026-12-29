import Attain16
noncomputable section
namespace GraphRegularity.ScanFailure
open Appendix

def Small (u : ℝ) := u = 1 ∨ u = 2
def Sep (s : I → ℝ) := s 0 < s 1 ∧ s 0 < s 2
def first (i : I) := decide (i = 0)
def last (i : I) := decide (i = 2)
def both (i : I) := decide (i ≠ 2)
def test (b : Bool) (u v : ℝ) : Cut I :=
  if b then
    if u = 1 then (last, if v = 1 then first else both)
    else (both,last)
  else (if u = 1 then first else both, if v = 1 then first else both)

def floorVal (b : Bool) (u v : ℝ) : ℝ :=
  if b then (if u*v=4 then 40/3 else 3*(u*v)+1)
  else (if u*v=4 then 9 else 4*(u*v))

variable {b : Bool} {l u v : ℝ} {s t : I → ℝ} {x : Mat I}

set_option maxHeartbeats 800000 in
theorem lower (h : Best b l u v s t x) (hu : Small u) (hv : Small v) :
    floorVal b u v ≤ raw b x := by
  by_cases he : b = true ∧ u = 2 ∧ v = 2
  · rcases he with ⟨rfl,rfl,rfl⟩
    simpa [floorVal,gain,show (2:ℝ)*2 = 4 by norm_num] using compare_raw h (by norm_num) valid
  have hp : 0 < u*v := by rcases hu with rfl|rfl <;> rcases hv with rfl|rfl <;> norm_num
  have ht : vol unitD (test b u v).1 = u ∧ vol unitD (test b u v).2 = v ∧
      rect (signed b) (test b u v) = floorVal b u v := by
    cases b <;> rcases hu with rfl|rfl <;> rcases hv with rfl|rfl <;>
      try solve | exact (he ⟨rfl,rfl,rfl⟩).elim
    all_goals
      norm_num [test,first,last,both,vol,unitD,signed,A,entries,rect,inside,
        floorVal,I,Fintype.sum_prod_type,Fin.sum_univ_succ] at ⊢
  rw [← ht.2.2]
  exact compare_cut h hp _ ht.1 ht.2.1

theorem small_of_sep (h : Guess u) (hs : Sep s) (h1 : ∀ i, s i ≤ 1)
    (he : s 0 + s 1 + s 2 = u) : Small u := by
  rcases h with h|h|h
  · exact Or.inl h
  · exact Or.inr h
  linarith [hs.1,h1 1,h1 2]

theorem no_separation (h : Best b l u v s t x) (hu : Guess u) (hv : Guess v)
    (hs : Sep s) (ht : Sep t) : False := by
  obtain ⟨su,tv,_⟩ := mass_eq h.1
  have a := small_of_sep hu hs (fun i => (h.1.1 i).2) su
  have c := small_of_sep hv ht (fun i => (h.1.2.1 i).2) tv
  have hlo := lower h a c
  have hx := h.1.2.2.1
  have boundG : G x < u ∧ G x < v ∧ 3*G x < u+v := by
    unfold G
    have h0 := (h.1.1 0).1
    have k0 := (h.1.2.1 0).1
    rcases hs with ⟨h1,h2⟩
    rcases ht with ⟨k1,k2⟩
    refine ⟨?_,?_,?_⟩ <;> linarith only [h0,k0,h1,h2,k1,k2,su,tv,
      (hx (0,2)).2.1,(hx (0,2)).2.2,(hx (2,0)).2.1,(hx (2,0)).2.2]
  have boundB : B x < u ∧ B x < v := by
    unfold B
    constructor <;> linarith only [hs.2,ht.2,su,tv,(hx (0,0)).2.1,(hx (0,0)).2.2,
      (hx (0,1)).2.1,(hx (0,1)).2.2,(hx (1,0)).2.1,(hx (1,0)).2.2]
  have bp : 0 ≤ B x := add_nonneg (add_nonneg (hx _).1 (hx _).1) (hx _).1
  have gp : 0 ≤ G x := add_nonneg (hx _).1 (hx _).1
  obtain ⟨hp,hm⟩ := raw_eq h.1
  rcases boundG with ⟨g1,g2,g3⟩
  rcases boundB with ⟨b1,b2⟩
  cases b <;> rcases a with rfl|rfl <;> rcases c with rfl|rfl <;>
    norm_num [floorVal] at hlo <;> linarith only [hp,hm,hlo,bp,gp,g1,g2,g3,b1,b2]

def threshold (s : I → ℝ) (r : ℝ) : I → Bool := fun i => decide (r ≤ s i)

theorem separates {r : ℝ} (he : threshold s r = target) : Sep s := by
  have h0 := congrFun he 0
  have h1 := congrFun he 1
  have h2 := congrFun he 2
  norm_num [threshold,target] at h0 h1 h2
  exact ⟨h0.trans_le h1,h0.trans_le h2⟩

theorem scan_fails (h : Best b l u v s t x) (hu : Guess u) (hv : Guess v)
    (r q : ℝ) (hc : 0 < size (threshold s r,threshold t q)) :
    let C := (threshold s r,threshold t q)
    3 * scoreOf C ^ 2 ≤ 100 ∧ |scoreOf C| < scoreOf win := by
  intro C
  have he : C ≠ win := fun he => no_separation h hu hv
    (separates (r := r) (congrArg Prod.fst he)) (separates (r := q) (congrArg Prod.snd he))
  exact ⟨gap _ hc he,strict_loss _ hc he⟩

end GraphRegularity.ScanFailure
