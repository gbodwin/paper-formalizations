import Directed.FairMeter
namespace Directed.Maker
open Finset LP
variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [LinearOrder J]

def key (x : J → ℚ) := (univ.sort (· ≤ ·) : List J).map x

theorem key_inj : Function.Injective (key (J:=J)) := by
  intro x y h
  funext j
  have e : j ∈ (univ.sort (· ≤ ·) : List J) := by simp
  obtain ⟨i,hi⟩ := List.mem_iff_get.mp e
  unfold key at h
  have eq := congrArg (fun a : List ℚ => a[i.val]?) h
  rw [List.getElem?_map,List.getElem?_map,List.getElem?_eq_getElem i.isLt] at eq
  simpa [← hi] using eq

def select (s : Finset (J → ℚ)) (h : s.Nonempty) : J → ℚ :=
  let t := (s.image key).min' (h.image key)
  s.choose (fun x => key x = t) (by
    obtain ⟨x,hx,e⟩ := mem_image.mp (min'_mem (s.image key) (h.image key))
    exact ⟨x,⟨hx,e⟩,fun y hy => key_inj (hy.2.trans e.symm)⟩)

theorem selected (s : Finset (J → ℚ)) (h : s.Nonempty) : select s h ∈ s :=
  choose_mem .. 

variable (A : I → J → ℚ) (b : I → ℚ) (d : J → ℚ)
instance primalDec (x : J → ℚ) : Decidable (Primal A b x) := by unfold Primal; infer_instance
instance dualDec (y : I → ℚ) : Decidable (Dual A d y) := by unfold Dual; infer_instance

def candidates (n : ℕ) :=
  let costs := ((Rational.vectors I n).filter (Dual A d)).image (fun y => ∑ i, b i*y i)
  (Rational.vectors J n).filter (fun x => Primal A b x ∧ (∑ j, d j*x j) ∈ costs)

variable {A b d}
theorem terminates {u : J → ℚ} {v : I → ℚ} (hu : Primal A b u) (hv : Dual A d v) :
    ∃ n, (candidates A b d n).Nonempty := by
  obtain ⟨x,y,hx,hy,e⟩ := LP.strong hu hv
  refine ⟨max (Rational.height x) (Rational.height y),x,mem_filter.mpr
    ⟨Rational.mem_vectors hx.1 (le_max_left ..),hx,mem_image.mpr
      ⟨y,mem_filter.mpr ⟨Rational.mem_vectors hy.1 (le_max_right ..),hy⟩,e.symm⟩⟩⟩

def solve (A : I → J → ℚ) (b : I → ℚ) (d u : J → ℚ) (v : I → ℚ) : J → ℚ :=
  if h : Primal A b u ∧ Dual A d v then
    let e := terminates h.1 h.2
    select _ (Nat.find_spec e)
  else u

theorem solve_spec {u : J → ℚ} {v : I → ℚ} (hu : Primal A b u) (hv : Dual A d v) :
    let x := solve A b d u v
    Primal A b x ∧ ∃ y, Dual A d y ∧ ∑ j, d j*x j = ∑ i, b i*y i := by
  unfold solve
  rw [dite_eq_left (And.intro hu hv)]
  obtain ⟨_,hx,he⟩ := mem_filter.mp (selected _ (Nat.find_spec (terminates hu hv)))
  obtain ⟨y,hy,e⟩ := mem_image.mp he
  exact ⟨hx,y,(mem_filter.mp hy).2,e.symm⟩
end Directed.Maker
