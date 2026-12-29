prelude
import Exposure
namespace WalkMix
open LocalGraph JointCover Grid Coins
variable {n u d D b : Nat} {x y : V n} {f : State n}
abbrev Banks (n : Nat) := List (V n) × List (V n)
def banks (u : Nat) (x y : V n) (f : State n) : Banks n :=
  let a := ((adj f x).erase y).take u
  (a,(((adj f y).erase x).filter fun z => decide (z ∉ a)).take u)
def pool (a : Banks n) := a.1.flatMap fun i => a.2.map (Prod.mk i)
def test (z : E n) (f : State n) := f (key z.1 z.2)
def bridges (u : Nat) (x y : V n) (f : State n) := points (pool (banks u x y f)) test f

structure Split (f : State n) (u : Nat) (x y : V n) (a : Banks n) : Prop where
  left : a.1.Nodup
  right : a.2.Nodup
  first : a.1.length = u
  second : a.2.length = u
  source : ∀ i ∈ a.1, i ∈ adj f x ∧ i ≠ y
  sink : ∀ j ∈ a.2, j ∈ adj f y ∧ j ≠ x ∧ j ∉ a.1

theorem divide (r : Regular f (4*u) D) (x y : V n) : Split f u x y (banks u x y f) := by
  have nd (x : V n) : (adj f x).Nodup := (row_nd _).filter _
  have le (x y : V n) : 4*u ≤ ((adj f x).erase y).length+1 := by
    have h := r.low x
    unfold deg at h
    by_cases he : y ∈ adj f x
    · rw [List.length_erase_of_mem he]; omega
    · rw [List.erase_of_not_mem he]; omega
  let a := ((adj f x).erase y).take u
  let l := (adj f y).erase x
  let c := l.filter fun z => decide (z ∉ a)
  have ha : a.length = u := by simp [a]; have := le x y; have := r.pos; omega
  have hl : l.Nodup := (nd _).erase _
  have sub : l ⊆ a ++ c := by
    intro z hz
    by_cases he : z ∈ a <;> simp [c,hz,he]
  have hc : u ≤ c.length := by
    have hh := hl.length_le_of_subset sub
    rw [List.length_append,ha] at hh
    have hh' : 4*u ≤ l.length+1 := le y x
    have := r.pos; omega
  change Split _ _ _ _ (a,c.take u)
  refine ⟨(List.take_sublist _ _).nodup ((nd _).erase _),
    (List.take_sublist _ _).nodup (hl.filter _),ha,by simp [Nat.min_eq_left hc],?_,?_⟩
  · intro i hi
    have he := List.take_subset u ((adj f x).erase y) hi
    exact ⟨List.erase_subset he,fun h => (nd x).not_mem_erase (h ▸ he)⟩
  · intro j hj
    obtain ⟨he,hf⟩ := List.mem_filter.mp (List.take_subset u c hj)
    exact ⟨List.erase_subset he,fun h => (nd y).not_mem_erase (h ▸ he),of_decide_eq_true hf⟩

variable {a : Banks n}
theorem pooled (z : E n) : z ∈ pool a ↔ z.1 ∈ a.1 ∧ z.2 ∈ a.2 := by
  cases z; simp [pool]
theorem pool_size (h : Split f u x y a) : (pool a).length = u*u := by
  rw [pool,List.length_flatMap]
  simpa [mass,h.first,h.second] using mconst a.1 a.2.length
theorem distinct (h : Split f u x y a) : (pool a).Nodup := by
  refine uniqJoin h.left Prod.fst (fun _ => uniqMap h.right ?_) ?_
  · exact fun _ _ he => (Prod.mk.inj he).2
  · intro _ _ he
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp he
    rfl

theorem exposed (hb : 0 < b) (h : Split f u x y a) :
    Trials (fiber (samples n b) (banks u x y) a) (pool a) test b := by
  apply restricted (w := fun z : E n => key z.1 z.2) hb (fun _ _ => pair _)
  · intro z hz w hw hn he
    rcases sides he with he|he
    · exact hn (Prod.ext he.1 he.2)
    · exact (h.sink _ ((pooled _).mp hz).2).2.2 (he.1 ▸ ((pooled _).mp hw).1)
  · intro z hz f₁ f₂ hh
    obtain ⟨hl,hr⟩ := (pooled _).mp hz
    have eq (v : V n) (hv : z.1 ≠ v) (hv' : z.2 ≠ v) : adj f₁ v = adj f₂ v := by
      apply List.filter_congr
      intro i _
      apply hh
      intro he
      exact (sides he).elim (fun e => hv e.1.symm) (fun e => hv' e.1.symm)
    rw [banks,banks,eq x ((neighbors _ _ _).mp (h.source _ hl).1).1 (h.sink _ hr).2.1,
      eq y (h.source _ hl).2 ((neighbors _ _ _).mp (h.sink _ hr).1).1]
end WalkMix
