import Hierarchy.Bernoulli
set_option autoImplicit false
namespace Hierarchy.Upper.Promote
open scoped Classical
open Finset
noncomputable section
variable {V : Type} [Fintype V] {p : ℝ} {A B C : Finset V} {G : Graph V} {x y z : V}

theorem member {D F : Set V} {u : V × V} (h : u ∈ pairs G D F) :
    u.1 ∈ D ∧ u.2 ∈ D ∧ ∃ m, Near G u.1 u.2 m ∧ ¬ Access G F m u.1 :=
  (mem_filter.mp h).2

theorem outside (h : (x,y) ∈ pairs G A B) : y ∉ B := by
  obtain ⟨_,_,m,u,v⟩ := member h
  exact fun b => v ⟨_,b,u⟩

theorem recover (h : (x,y) ∈ pairs G A B) (k : (x,z) ∈ pairs G A C)
    (e : insert y B = insert z C) : y = z ∧ B = C := by
  have eq : y = z := by
    by_contra d
    have a := mem_insert_self y B
    have b := mem_insert_self z C
    rw [e] at a
    rw [← e] at b
    obtain ⟨_,_,m,u,v⟩ := member h
    obtain ⟨_,_,n,r,t⟩ := member k
    rcases le_total m n with l|l
    · exact t ⟨y,(mem_insert.mp a).resolve_left d,u.weaken l⟩
    · exact v ⟨z,(mem_insert.mp b).resolve_left (Ne.symm d),r.weaken l⟩
  subst z
  exact ⟨rfl,by simpa [erase_insert (outside h),erase_insert (outside k)] using congrArg (fun t : Finset V => t.erase y) e⟩

omit [Fintype V] in
theorem shift (p : ℝ) (b : B ⊆ A) (a : y ∈ A) (d : y ∉ B) :
    p * mass A p B = (1-p)*mass A p (insert y B) := by
  have k := card_le_card (insert_subset a b)
  rw [card_insert_of_notMem d] at k
  unfold mass
  rw [card_insert_of_notMem d, show A.card-B.card=A.card-(B.card+1)+1 by omega,
    pow_succ,pow_succ]
  ring

abbrev Key (V : Type) := Σ _ : Finset V, V × V

def code (t : Key V) : Finset V × V := (insert t.2.2 t.1,t.2.1)

/-- One successful insertion identifies the newly promoted vertex uniquely,
even with ties in distances and even in disconnected graphs. -/
theorem conditional (G : Graph V) (A : Finset V) (h : 0 ≤ p) (k : p ≤ 1) :
    p * avg A p (fun B => ((pairs G A B).card:ℝ)) ≤ (1-p)*A.card := by
  let T := A.powerset.sigma (fun B => pairs G A B)
  let f : Finset V × V → ℝ := fun q => (1-p)*mass A p q.1
  have sub : T.image code ⊆ A.powerset ×ˢ A := by
    intro q b
    obtain ⟨⟨B,x,y⟩,t,rfl⟩ := mem_image.mp b
    obtain ⟨a,c⟩ := mem_sigma.mp t
    obtain ⟨hx,hy,_⟩ := member c
    exact mem_product.mpr ⟨mem_powerset.mpr (insert_subset hy (mem_powerset.mp a)),hx⟩
  have inj : Set.InjOn code (T : Set (Key V)) := by
    rintro ⟨B,x,y⟩ b ⟨C,u,z⟩ c e
    change (insert y B,x) = (insert z C,u) at e
    obtain ⟨a,rfl⟩ := Prod.mk.inj e
    obtain ⟨rfl,rfl⟩ := recover (show (x,y) ∈ pairs G A B from (mem_sigma.mp b).2)
      (show (x,z) ∈ pairs G A C from (mem_sigma.mp c).2) a
    rfl
  calc
    _ = ∑ t ∈ T, p * mass A p t.1 := by
      rw [sum_sigma,avg,mul_sum]
      apply sum_congr rfl
      intro B _
      simp only [sum_const,nsmul_eq_mul]
      ring
    _ = ∑ t ∈ T.image code, f t := by
      rw [sum_image inj]
      apply sum_congr rfl
      rintro ⟨B,x,y⟩ b
      obtain ⟨a,c⟩ := mem_sigma.mp b
      have m : (x,y) ∈ pairs G A B := c
      exact shift p (mem_powerset.mp a) (member m).2.1 (outside m)
    _ ≤ ∑ t ∈ A.powerset ×ˢ A, f t :=
      sum_le_sum_of_subset_of_nonneg sub fun _ _ _ => mul_nonneg (sub_nonneg.mpr k) (pos h k _ _)
    _ = _ := by
      rw [sum_product]
      simp only [f,sum_const,nsmul_eq_mul,← mul_sum,total]
      ring

theorem expected_pairs (G : Graph V) (T : Finset V) {q r : ℝ}
    (hq : 0 < q) (hq' : q ≤ 1) (hr : 0 < r) (hr' : r ≤ q) :
    avg T q (fun A => avg A (r/q) (fun B => ((pairs G A B).card:ℝ))) ≤
      (T.card:ℝ)*q*(q-r)/r := by
  have hp : 0 < r/q := by positivity
  have hp' : r/q ≤ 1 := (div_le_one hq).mpr hr'
  calc
    _ ≤ avg T q (fun A => ((1-r/q)/(r/q))*(A.card:ℝ)) := by
      apply mono hq.le hq'
      intro A _
      rw [div_mul_eq_mul_div]
      exact (le_div_iff₀' hp).mpr (conditional G A hp.le hp')
    _ = _ := by
      rw [scale T q _ (fun A => (A.card:ℝ)),mean]
      field_simp
end
end Hierarchy.Upper.Promote
