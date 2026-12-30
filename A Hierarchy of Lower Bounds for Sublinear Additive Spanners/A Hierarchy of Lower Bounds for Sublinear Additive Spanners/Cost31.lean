import Prefix31
set_option autoImplicit false
open Hierarchy Hierarchy.Upper Hierarchy.Upper.Promote Finset
open scoped Classical
noncomputable section
namespace Zero31
variable {V : Type} [Fintype V] {G : Graph V} {A B C : Finset V} {x y z : V}

theorem recover (h : (x,y) ∈ fringe G A B) (k : (x,z) ∈ fringe G C B)
    (e : insert y A = insert z C) : y = z ∧ A = C := by
  have same : y = z := by
    by_contra d
    have a := mem_insert_self y A
    have b := mem_insert_self z C
    rw [e] at a
    rw [← e] at b
    obtain ⟨xy,m,u,v⟩ := (mem_filter.mp h).2
    obtain ⟨xz,l,s,t⟩ := (mem_filter.mp k).2
    rcases le_total m l with ml|lm
    · exact s ((v z ((mem_insert.mp b).resolve_left (Ne.symm d)) xz).more ml)
    exact u ((t y ((mem_insert.mp a).resolve_left d) xy).more lm)
  subst z
  exact ⟨rfl,by simpa [erase_insert (absent h),erase_insert (absent k)] using congrArg (fun t : Finset V => t.erase y) e⟩

omit [Fintype V] in
theorem mass_step (p : ℝ) (d : y ∉ A) (b : B ⊆ A) :
    mass (insert y A) p B = (1-p)*mass A p B := by
  have h := card_le_card b
  unfold mass
  rw [card_insert_of_notMem d,show A.card+1-B.card=A.card-B.card+1 by omega,pow_succ]
  ring

abbrev Outcome (V : Type) := Σ _ : Finset V, Finset V
def space (V : Type) [Fintype V] : Finset (Outcome V) := univ.powerset.sigma powerset

def insertCode (t : Σ _ : Outcome V, V × V) : Outcome V × V :=
  (⟨insert t.2.2 t.1.1,t.1.2⟩,t.2.1)

/-- Switch a missed vertex to a first-level success, leaving its promotion off.
Together with the vertex owning the incidence the new outcome recovers the old one. -/
theorem budget (G : Graph V) {q p : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 1) (hp : 0 ≤ p) (hp' : p ≤ 1) :
    q*(1-p)*avg univ q (fun A => avg A p (fun B => ((fringe G A B).card:ℝ))) ≤
      (1-q)*Fintype.card V := by
  let T := (space V).sigma (fun s => fringe G s.1 s.2)
  let f : Outcome V × V → ℝ := fun t => (1-q)*mass univ q t.1.1*mass t.1.1 p t.1.2
  have sub : T.image insertCode ⊆ space V ×ˢ (univ : Finset V) := by
    intro u b
    obtain ⟨⟨⟨A,B⟩,x,y⟩,t,rfl⟩ := mem_image.mp b
    have h : B ⊆ A := mem_powerset.mp (mem_sigma.mp (mem_sigma.mp t).1).2
    exact mem_product.mpr ⟨mem_sigma.mpr ⟨mem_powerset.mpr (subset_univ _),
      mem_powerset.mpr (h.trans (subset_insert _ _))⟩,mem_univ _⟩
  have inj : Set.InjOn insertCode (T : Set (Σ _ : Outcome V, V × V)) := by
    rintro ⟨⟨A,B⟩,x,y⟩ b ⟨⟨C,D⟩,u,z⟩ c e
    have ac : insert y A = insert z C := congrArg (fun t => t.1.1) e
    have bd : B = D := congrArg (fun t => t.1.2) e
    have xu : x = u := congrArg Prod.snd e
    subst D u
    obtain ⟨rfl,rfl⟩ := recover (show (x,y) ∈ fringe G A B from (mem_sigma.mp b).2)
      (show (x,z) ∈ fringe G C B from (mem_sigma.mp c).2) ac
    rfl
  calc
    _ = ∑ t ∈ T, q*(1-p)*mass univ q t.1.1*mass t.1.1 p t.1.2 := by
      simp only [T,space,sum_sigma,avg,mul_sum,sum_const,nsmul_eq_mul]
      apply sum_congr rfl
      intro A _
      apply sum_congr rfl
      intro B _
      ring
    _ = ∑ t ∈ T.image insertCode, f t := by
      rw [sum_image inj]
      apply sum_congr rfl
      rintro ⟨⟨A,B⟩,x,y⟩ b
      have h : B ⊆ A := mem_powerset.mp (mem_sigma.mp (mem_sigma.mp b).1).2
      have d := absent (show (x,y) ∈ fringe G A B from (mem_sigma.mp b).2)
      simp only [insertCode,f]
      rw [mass_step p d h,← Promote.shift q (subset_univ A) (mem_univ y) d]
      ring
    _ ≤ ∑ t ∈ space V ×ˢ (univ : Finset V), f t := by
      apply sum_le_sum_of_subset_of_nonneg sub
      exact fun _ _ _ => mul_nonneg (mul_nonneg (sub_nonneg.mpr hq') (pos hq hq' _ _)) (pos hp hp' _ _)
    _ = _ := by
      rw [sum_product]
      simp only [space,sum_sigma,f,card_univ,sum_const,nsmul_eq_mul,← mul_sum,total,mul_one]
      ring
end Zero31
end
