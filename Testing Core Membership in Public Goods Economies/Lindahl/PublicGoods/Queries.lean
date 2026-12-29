import PublicGoods.Saddle
set_option autoImplicit false
noncomputable section
open Set
open scoped Classical
namespace PublicGoods.Economy

variable {ι : Type} [Fintype ι]

structure GainOut [Nonempty ι] (E : Economy ι) (a t : Vec ι) where
  x : Vec ι
  value : ℝ
  opt : E.Opt a t x
  eq : value = E.gain t x

structure LabelOut (c : Vec ι) where
  index : ι
  value : ℝ
  opt : vertex index ∈ simplex ι ∧ IsMinOn (cost c) (simplex ι) (vertex index)
  eq : value = c index

theorem LabelOut.min {c : Vec ι} (o : LabelOut c) (j : ι) : o.value ≤ c j :=
  o.eq.le.trans ((simplex_lp c o.index).mp o.opt j)

inductive Query : Type → Type 1 where
  | gain {ι : Type} [Fintype ι] [Nonempty ι] (E : Economy ι) (a t : Vec ι) (ha : a ∈ Box) : Query (GainOut E a t)
  | label {ι : Type} [Fintype ι] [Nonempty ι] (c : Vec ι) : Query (LabelOut c)
  | dual {ι : Type} [Fintype ι] [Nonempty ι] (E : Economy ι) (x : Vec ι) (hx : x ∈ Box)
      (hn : ∀ y ∈ Icc 0 x, ¬ ∀ i, E.u x i < E.u y i) : Query {p // E.Multiplier x p 0}
  | linear {ι : Type} [Fintype ι] (x : Vec ι) (p : Price ι) (hne : (LP x p 0).Nonempty) :
      Query {v // v ∈ LP x p 0 ∧ IsMaxOn mass (LP x p 0) v}

abbrev Solver := ∀ {X : Type}, Query X → X

def finiteSolver : Solver := by
  intro X q
  cases q with
  | gain E a t ha =>
    let x := maximize exactOracle E a t ha
    exact ⟨x.val,_,x.prop,rfl⟩
  | label c =>
    have he := Finset.exists_min_image Finset.univ c Finset.univ_nonempty
    exact ⟨he.choose,_,(simplex_lp _ _).mpr (fun j => he.choose_spec.2 j (Finset.mem_univ _)),rfl⟩
  | dual E x hx hn => exact ⟨_,(multiplier_exists hx hn).choose_spec⟩
  | linear x p hne => exact linearQuery exactOracle x p hne

/-- Each multiplier has an ordinary nonnegative array representation. -/
def entry (i j : ι) : Rows ι := fun k l => if k = i ∧ l = j then 1 else 0

theorem entries (p : Price ι) (Y : Rows ι) : p Y = ∑ i, ∑ j, Y i j * p (entry i j) := by
  have he : ∑ i, ∑ j, Y i j • entry i j = Y := by
    ext k l
    simp [Finset.sum_apply,entry,ite_and]
  calc
    p Y = p (∑ i, ∑ j, Y i j • entry i j) := congrArg p he.symm
    _ = _ := by simp [map_sum]

theorem Multiplier.weights {E : Economy ι} {x : Vec ι} {p : Price ι} {z : ℝ}
    (h : E.Multiplier x p z) :
    (∀ i j, 0 ≤ p (entry i j)) ∧ (∑ i, ∑ j, p (entry i j)) = 1 := by
  constructor
  · intro i j
    have he : (0 : Rows ι) ≤ entry i j := by
      intro k l
      simp [entry]
      split <;> norm_num
    simpa using h.1 he
  simpa [h.2.1] using (entries p 1).symm

end PublicGoods.Economy

