import PublicGoods.Removal
set_option autoImplicit false
noncomputable section
open Set
open scoped Classical
namespace PublicGoods

/-- An exact optimizer. Every use supplies convexity and attainment proofs. -/
structure Oracle where
  solve : ∀ {X : Type} [AddCommGroup X] [Module ℝ X] (s : Set X) (f : X → ℝ),
    Convex ℝ s → ConcaveOn ℝ s f → (∃ y ∈ s, IsMaxOn f s y) →
    {y // y ∈ s ∧ IsMaxOn f s y}

def exactOracle : Oracle where
  solve _ _ _ _ h := ⟨h.choose,h.choose_spec⟩

variable {ι : Type} [Fintype ι]
namespace Economy

def maximize [Nonempty ι] (O : Oracle) (E : Economy ι) (a t : Vec ι) (ha : a ∈ Box) :
    {x // E.Opt a t x} :=
  O.solve (Icc 0 a) (E.gain t) (convex_Icc _ _) (E.gain_concave t ha) (E.program3 t ha)

def priceQuery (O : Oracle) (E : Economy ι) (x : Vec ι) (hx : x ∈ Box)
    (hn : ∀ y ∈ Icc 0 x, ¬ ∀ i, E.u x i < E.u y i) : {p // p ∈ E.Prices x} :=
  let p := O.solve (E.Prices x) (fun _ => 0) (E.prices_convex x)
    (concaveOn_const _ (E.prices_convex x)) (by
      obtain ⟨q,hq⟩ := prices_exist hx hn
      exact ⟨q,hq,fun _ _ => (le_refl (0:ℝ))⟩)
  ⟨p.val,p.prop.1⟩

theorem mass_concave (x : Vec ι) (p : Price ι) : ConcaveOn ℝ (LP x p 0) mass := by
  refine ⟨lp_convex _ _ _, ?_⟩
  intro y _ z _ a b _ _ _
  simp [mass,Finset.sum_add_distrib,Finset.mul_sum]

def linearQuery (O : Oracle) (x : Vec ι) (p : Price ι) (hne : (LP x p 0).Nonempty) :
    {v // v ∈ LP x p 0 ∧ IsMaxOn mass (LP x p 0) v} :=
  O.solve (LP x p 0) mass (lp_convex _ _ _) (mass_concave x p)
    ((lp_compact _ _ _).exists_isMaxOn hne mass_cont.continuousOn)

def Possible (E : Economy ι) (a t b : Vec ι) :=
  b ∈ Icc 0 a ∧ ∀ i, 0 < b i → t i < E.u b i

inductive Reply (E : Economy ι) (a t : Vec ι) where
  | found (b : Vec ι) (hb : b ∈ Icc 0 a) (hg : ∀ i, t i < E.u b i)
  | drop (i : ι) (q : ℕ) (cost : q ≤ 3) (safe : ∀ b, E.Possible a t b → b i = 0)

/-- One call to maximize gain, then at most two more calls to obtain
a separating price and a mass-maximizing balanced reduction. -/
def step [Nonempty ι] (O : Oracle) (E : Economy ι) (a t : Vec ι) (ha : a ∈ Box)
    (ht : E.u a ≤ t) : E.Reply a t := by
  let x := maximize O E a t ha
  by_cases h : 0 < E.gain t x.val
  · exact .found x.val x.prop.1 (fun i => sub_pos.mp (gain_lt.mp h i))
  have hn := le_of_not_gt h
  by_cases hz : ∃ i, x.val i = 0
  · exact .drop hz.choose 1 (by decide) fun b hb => le_antisymm
      (((lemma19 ha x.prop hn hb.1 hb.2) hz.choose).trans hz.choose_spec.le)
      (hb.1.1 _)
  have hx : ∀ i, 0 < x.val i := fun i => lt_of_le_of_ne (x.prop.1.1 i)
    (fun hi => hz ⟨i,hi.symm⟩)
  have hbox : x.val ∈ Box := ⟨x.prop.1.1,x.prop.1.2.trans ha.2⟩
  have h18 := lemma18 ha ht x.prop hn
  let p := priceQuery O E x.val hbox h18.2
  have hne : (LP x.val p.val 0).Nonempty := (hit_exists p.prop hx).imp fun _ h => h.1
  let v := linearQuery O x.val p.val hne
  have hi := lp_optimal_hits p.prop hx v.prop.1 v.prop.2
  refine .drop hi.choose 3 (by decide) ?_
  intro b hb
  exact lemma21 p.prop hbox v.prop.1 hi.choose_spec
    ⟨hb.1.1,lemma19 ha x.prop hn hb.1 hb.2⟩ (fun j hj => (h18.1 j).trans_lt (hb.2 j hj))

end Economy
end PublicGoods
