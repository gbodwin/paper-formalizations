import PartFill
namespace GraphRegularity.Gate.Trial.Partition.Looped
open Machine Addr Cost Handoff
variable {n k U κ : ℕ} {ε : ℚ} {g : Fin n → Fin n → Bool}
variable {V : Type} [DecidableEq V]
theorem skip (n : ℕ) (f t : Tape) (x y : Rows) :
    Within step t.length (.skip n f (t.map some ++ x) y) (.skip n f x y) := by
  induction t with
  | nil => exact .exactT (.refl _)
  | cons _ _ ih => exact .cons rfl ih
theorem flip (n : ℕ) (f : Tape) (x y : Rows) :
    Within step (x.length+1) (.flip n f x y) (.skip n f (x.reverse++y) []) := by
  induction x generalizing y with
  | nil => exact .one rfl
  | cons _ _ ih =>
    rw [List.reverse_cons,List.append_assoc,List.singleton_append]
    exact .cons rfl (ih _)
def stride (n : ℕ) := 1+(n+1)*each n+n
def expand (f : V → Bool) (l : List V) (L : List (Finset V)) :=
  L.flatMap (fun S => slices f l S 0 l.length)
theorem traverse (f : V → Bool) (l : List V) (hl : l.Nodup) (L : List (Finset V))
    (h : ∀ S ∈ L, ∀ i ∈ S, f i = true) (y : Rows) :
    let t := tags f l
    Within step (L.length*stride l.length+1)
      (.skip l.length t (Pool.input (l.filter f) L).reverse y)
      (.done l.length t (Pool.input l (expand f l L) ++ y)) := by
  intro t
  induction L generalizing y with
  | nil => rw [List.length_nil,zero_mul];exact .one rfl
  | cons S L ih =>
    let x := (Pool.input (l.filter f) L).reverse
    let a := Gate.mask (l.filter f) S
    have le : a.length ≤ l.length := by
      simp only [a,Gate.mask,List.length_map];exact List.length_filter_le _ _
    have e := fill f l hl S (h S (by simp)) l.length 0 x y
    rw [zero_add] at e
    have u := skip l.length t a x (Pool.input l (slices f l S 0 l.length)++y)
    have i := ih (fun R r => h R (by simp [r])) (Pool.input l (slices f l S 0 l.length)++y)
    have p : Pool.input l (expand f l (S::L)) = Pool.input l (expand f l L) ++
        Pool.input l (slices f l S 0 l.length) := by
      simp [Pool.input,expand]
    rw [p,List.append_assoc,Pool.inputCons,List.reverse_append]
    rw [show (Gate.row (Gate.mask (l.filter f) S).reverse).reverse=none::a.map some by
      simp [Gate.row,a]]
    refine Within.mono (.cons rfl ((e.trans u).trans i)) ?_
    rw [List.length_cons,Nat.succ_mul L.length]; unfold stride;omega
end GraphRegularity.Gate.Trial.Partition.Looped
