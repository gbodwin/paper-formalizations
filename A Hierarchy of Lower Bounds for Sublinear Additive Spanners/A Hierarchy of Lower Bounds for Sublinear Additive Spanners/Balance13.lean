import Mixed13
set_option autoImplicit false
open Hierarchy Hierarchy.Upper Hierarchy.Upper.Promote Finset
open scoped Classical
noncomputable section
namespace Independent13
variable {V : Type} [Fintype V] {γ : ℕ} {q r : ℝ}

theorem bill (G : Graph V) (hq : 0 < q) (hq' : q ≤ 1) (hr : 0 < r) (hr' : r < q) :
    law q r (fun A B : Finset V => ((pairs G A B).card:ℝ)) ≤ 2*((Fintype.card V:ℝ)*q^2/r) := by
  let t := q+r-q*r
  obtain ⟨hp,hu,hv,_,hw⟩ := combined hq hq' hr hr' (rfl : t = _)
  have c := expected_pairs G univ hp hu hr hv.le
  rw [card_univ] at c
  unfold law
  apply le_trans _ ((coupling (rfl : t = _) hp univ
    (fun A B : Finset V => ((pairs G A B).card:ℝ))).le.trans (c.trans ?_))
  · apply Promote.mono hq.le hq'
    intro A _
    apply Promote.mono hr.le (hr'.le.trans hq')
    intro B _
    apply Nat.cast_le.mpr
    apply card_le_card
    intro z h
    obtain ⟨a,b,f⟩ := Promote.member h
    have put (C F : Set V) (j : z.1 ∈ C) (k : z.2 ∈ C)
        (l : ∃ n, Near G z.1 z.2 n ∧ ¬Access G F n z.1) : z ∈ pairs G C F :=
      mem_filter.mpr ⟨mem_univ _,j,k,l⟩
    exact put _ _ (mem_union_left _ a) (mem_union_left _ b) f
  · have l : t-r ≤ q := by unfold t;nlinarith
    calc
      _ ≤ (Fintype.card V:ℝ)*(2*q)*q/r := by gcongr
      _ = _ := by ring

theorem paid (G : Graph V) (E : Finset V → Edges V)
    (base : ∀ A, Local G (subgraph G (E A)) A 1 0 γ)
    (hq : 0 < q) (hq' : q ≤ 1) (hr : 0 < r) (hr' : r < q) :
    ∃ P : Finset V → Finset V → Edges V,
      (∀ A B, Disjoint (P A B) (E A) ∧ (∀ e ∈ P A B, G.adj e.1 e.2) ∧
       Walk13.Stage G (subgraph G (E A ∪ P A B)) B γ) ∧
      law q r (fun A B : Finset V => ((P A B).card:ℝ)) ≤
        4*(4*γ+1:ℝ)*((Fintype.card V:ℝ)*q^2/r) := by
  choose D inc cost ok using fun A B : Finset V => Walk13.purchase (base A) B
  let P (A B : Finset V) := (D A B \ E A).filter fun e => G.adj e.1 e.2
  refine ⟨P,?_,?_⟩
  · intro A B
    refine ⟨Disjoint.mono_left (filter_subset _ _) sdiff_disjoint,fun _ h => (mem_filter.mp h).2,?_⟩
    have keep (x y : V) (h : (subgraph G (D A B)).adj x y) :
        (subgraph G (E A ∪ P A B)).adj x y := by
      refine ⟨h.1,?_⟩
      have step (u v : V) (e : (u,v) ∈ D A B) (a : G.adj u v) :
          (u,v) ∈ E A ∪ P A B := by
        by_cases b : (u,v) ∈ E A
        · exact mem_union_left _ b
        exact mem_union_right _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨e,b⟩,a⟩)
      exact h.2.imp (fun e => step _ _ e h.1) (fun e => step _ _ e (G.symm h.1))
    exact fun x y n w => (ok A B x y n w).imp_left fun a => a.lift keep
  calc
    _ ≤ law q r (fun A B : Finset V => (2*(4*γ+1:ℝ))*((pairs G A B).card:ℝ)) := by
      apply Promote.mono hq.le hq'
      intro A _
      apply Promote.mono hr.le (hr'.le.trans hq')
      intro B _
      have e := card_sdiff_add_card_eq_card (inc A B)
      have u := cost A B
      have a : (P A B).card ≤ 2*((pairs G A B).card*(4*γ+1)) :=
        le_trans (card_filter_le _ _) (by omega)
      dsimp only
      rw [mul_assoc,mul_comm (4*(γ:ℝ)+1)]
      exact_mod_cast a
    _ ≤ _ := by
      simp only [law,Promote.scale]
      exact (mul_le_mul_of_nonneg_left (Independent13.bill G hq hq' hr hr') (by positivity :
        (0:ℝ) ≤ 2*(4*γ+1:ℝ))).trans (le_of_eq (by ring))

/-- The balanced high-girth schedule is parametrized by a = 1/q^(1/γ). -/
theorem rates {a : ℝ} (ha : 1 < a) (hg : 1 ≤ γ) :
    let u := (1:ℝ)/a^γ
    let v := (1:ℝ)/a^(2*γ+1)
    0 < v ∧ v < u ∧ u < 1 ∧ u^2/v = a ∧ (v ≤ u^3 ↔ γ = 1) := by
  intro u v
  have hp : 0 < a := by linarith
  have hu : u < 1 := (div_lt_one (by positivity : 0 < a^γ)).mpr (one_lt_pow₀ ha (by omega))
  refine ⟨by unfold v;positivity,one_div_lt_one_div_of_lt (by positivity)
    (pow_lt_pow_right₀ ha (by omega)),hu,?_,?_⟩
  · unfold u v
    rw [pow_succ a (2*γ),pow_mul' a 2 γ]
    field_simp
  · unfold u v
    rw [div_pow,one_pow,← pow_mul,one_div_le_one_div (by positivity) (by positivity),
      pow_le_pow_iff_right₀ ha]
    omega

theorem balanced (G : Graph V) (E : Finset V → Edges V)
    (base : ∀ A, Local G (subgraph G (E A)) A 1 0 γ) {a : ℝ} (ha : 1 < a) (hg : 1 ≤ γ) :
    ∃ P : Finset V → Finset V → Edges V,
      (∀ A B, Disjoint (P A B) (E A) ∧ (∀ e ∈ P A B, G.adj e.1 e.2) ∧
       Walk13.Stage G (subgraph G (E A ∪ P A B)) B γ) ∧
      law (1/a^γ) (1/a^(2*γ+1)) (fun A B : Finset V => ((P A B).card:ℝ)) ≤
        4*(4*γ+1:ℝ)*(Fintype.card V*a) := by
  obtain ⟨hr,l,u,g,_⟩ := rates ha hg
  obtain ⟨P,t,c⟩ := paid G E base (hr.trans l) u.le hr l
  rw [mul_div_assoc,g] at c
  exact ⟨P,t,c⟩
end Independent13
end
