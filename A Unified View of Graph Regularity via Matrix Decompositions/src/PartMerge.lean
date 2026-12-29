import PartNineteen
namespace GraphRegularity.Gate.Trial.Partition.Looped
open Machine Addr Cost Handoff
variable {n k U κ : ℕ} {ε : ℚ} {g : Fin n → Fin n → Bool}
variable {V : Type} [DecidableEq V]
def tags (f : V → Bool) (l : List V) := l.map f
def subset (f : V → Bool) (l : List V) (S : Finset V) (k : ℕ) :=
  S ∪ ((l.filter fun i => !(f i)).take k).toFinset
def spread : Tape → Tape → ℕ → Tape
  | true::t,b::x,k => b :: spread t x k
  | false::t,x,0 => false :: spread t x 0
  | false::t,x,k+1 => true :: spread t x k
  | _,_,_ => []
theorem spreadEq (f : V → Bool) (l : List V) (hl : l.Nodup)
    (S : Finset V) (hs : ∀ i ∈ S, f i = true) (k : ℕ) :
    spread (tags f l) (Gate.mask (l.filter f) S) k = Gate.mask l (subset f l S k) := by
  induction l generalizing k with
  | nil => rfl
  | cons i l ih =>
    obtain ⟨hi,h⟩ := List.nodup_cons.mp hl
    have a (v : ℕ) : i ∉ ((l.filter fun i => !(f i)).take v).toFinset := by
      intro z
      exact hi (List.mem_filter.mp (List.take_subset _ _ (List.mem_toFinset.mp z))).1
    have e (v : ℕ) : Gate.mask l (S ∪ insert i ((l.filter fun i => !(f i)).take v).toFinset) =
        Gate.mask l (subset f l S v) := by
      apply List.map_congr_left
      intro j hj
      have z : j ≠ i := by rintro rfl;exact hi hj
      simp [Gate.mark,subset,z]
    have t := ih h
    cases u : f i with
    | true =>
      simp only [tags,List.map_cons,List.filter_cons,u,Bool.not_true,Bool.false_eq_true,
        ↓reduceIte,Gate.mask,spread,subset] at t ⊢
      rw [t]
      simp [Gate.mark,a]
    | false =>
      have z : i ∉ S := fun y => Bool.false_ne_true (u.symm.trans (hs i y))
      cases k with
      | zero => simpa [tags,spread,subset,Gate.mask,Gate.mark,u,z] using t 0
      | succ k =>
        simp only [tags,List.map_cons,List.filter_cons,u,Bool.not_false,Bool.false_eq_true,↓reduceIte,
          Gate.mask,spread,subset,List.take_succ_cons,List.toFinset_cons] at t e ⊢
        rw [t,e]
        simp [Gate.mark]
end GraphRegularity.Gate.Trial.Partition.Looped
