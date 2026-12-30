import Charge31
import Cost31
set_option autoImplicit false
open Hierarchy Hierarchy.Upper Hierarchy.Upper.Promote Finset
open scoped Classical
noncomputable section
namespace Zero31
variable {V : Type} [Fintype V] {G : Graph V} {A B : Finset V}

def Covers (G : Graph V) (A B : Finset V) (D : Edges V) :=
  ∀ x ∈ A, ∀ y ∈ A, ∀ n, Near G x y n → ¬ Access G B n x →
    Near (subgraph G D) x y (n+2)

omit [Fintype V] in
theorem Covers.join {D : Edges V} (c : Covers G A B D) (L : ℕ) :
    Join G (subgraph G D) A B L 2 0 := by
  intro x a y b n _ w
  by_cases h : Near (subgraph G D) x y (n+2)
  · exact Or.inl h
  exact Or.inr ⟨Classical.byContradiction (fun d => h (c x a y b n w d)),
    Classical.byContradiction (fun d => h (c y b x a n w.flip d).flip)⟩

theorem buy (G : Graph V) (A B : Finset V) :
    ∃ D : Edges V, D.card ≤ Fintype.card V + (fringe G A B).card + 6*(pairs G A B).card ∧
      (∀ e ∈ D, G.adj e.1 e.2) ∧ Covers G A B D := by
  obtain ⟨E,hE,base⟩ := seed G A B
  let pool := (univ : Finset (Edges V)).filter fun D =>
    E ⊆ D ∧ D.card ≤ E.card + (score G A B 1 D).card
  have non : pool.Nonempty := ⟨E,mem_filter.mpr ⟨mem_univ _,by simp⟩⟩
  obtain ⟨D,hD,hmax⟩ := exists_max_image pool Finset.card non
  have ⟨h,hc⟩ := (mem_filter.mp hD).2
  let F := D.filter fun e => G.adj e.1 e.2
  refine ⟨F,(card_filter_le _ _).trans ?_,fun e b => (mem_filter.mp b).2,?_⟩
  · have g := score_le G A B 1 D
    omega
  have keep : ∀ x y, (subgraph G D).adj x y → (subgraph G F).adj x y := by
    rintro x y ⟨a,b|b⟩
    · exact ⟨a,Or.inl (mem_filter.mpr ⟨b,a⟩)⟩
    exact ⟨a,Or.inr (mem_filter.mpr ⟨b,G.symm a⟩)⟩
  intro x hx y hy n w far
  obtain ⟨m,hm,t⟩ := w.min
  have u : Near (subgraph G D) x y (m+2) := by
    by_contra bad
    obtain ⟨J,he,hl,hs⟩ := augment (base.more h) hx hy t (fun a => far (a.more hm)) bad
    exact hl.not_ge (hmax J (mem_filter.mpr ⟨mem_univ _,h.trans he,by omega⟩))
  exact (u.lift keep).weaken (by omega)

def mean (q p : ℝ) (f : Finset V → Finset V → ℝ) :=
  avg univ q (fun A => avg A p (f A))

theorem bill (G : Graph V) {q r : ℝ} (hq : 0 < q) (hq' : q ≤ 1)
    (hr : 0 < r) (hr' : r < q) :
    mean q (r/q) (fun A B => (Fintype.card V:ℝ) + (fringe G A B).card +
      6*(pairs G A B).card) ≤
      Fintype.card V + (1-q)*Fintype.card V/(q*(1-r/q)) +
      6*((Fintype.card V:ℝ)*q*(q-r)/r) := by
  have hp : 0 < r/q := by positivity
  have hu : r/q < 1 := (div_lt_one hq).mpr hr'
  have h := budget G hq.le hq' hp.le hu.le
  have t := (le_div_iff₀' (mul_pos hq (sub_pos.mpr hu))).mpr h
  have g := expected_pairs G univ hq hq' hr hr'.le
  rw [card_univ] at g
  unfold mean
  simp only [Promote.add,Promote.const,Promote.scale]
  exact add_le_add (add_le_add le_rfl t) (mul_le_mul_of_nonneg_left g (by norm_num))

theorem scale_bound {q r n : ℝ} (hn : 0 ≤ n) (hq : 0 < q) (hq' : q ≤ 1)
    (hr : 0 < r) (hr' : r < q) (h : r ≤ q^3) :
    n+(1-q)*n/(q*(1-r/q))+6*(n*q*(q-r)/r) ≤ 8*(n*q^2/r) := by
  have hu : r/q < 1 := (div_lt_one hq).mpr hr'
  have g : r/q ≤ q := by
    apply (div_le_iff₀ hq).mpr
    exact h.trans (by nlinarith [mul_le_of_le_one_right (sq_nonneg q) hq'])
  have a : (1-q)*n/(q*(1-r/q)) ≤ n/q := by
    rw [div_le_div_iff₀ (mul_pos hq (sub_pos.mpr hu)) hq]
    linarith only [mul_le_mul_of_nonneg_right g (mul_nonneg hn hq.le)]
  have b : n/q ≤ n*q^2/r := by
    rw [div_le_div_iff₀ hq hr]
    linarith only [mul_le_mul_of_nonneg_left h hn]
  have c : n ≤ n/q := (le_div_iff₀ hq).mpr (mul_le_of_le_one_right hn hq')
  have d : n*q*(q-r)/r ≤ n*q^2/r := by
    apply div_le_div_of_nonneg_right _ hr.le
    linarith only [show 0 ≤ n*q*r by positivity]
  linarith

/-- Full strict balls, arbitrary initial edges, no radius cutoff. -/
theorem theorem_3_1 (G : Graph V) {q r : ℝ} (hq : 0 < q) (hq' : q ≤ 1)
    (hr : 0 < r) (hr' : r < q) (h : r ≤ q^3) :
    ∃ P : Finset V → Finset V → Edges V,
      (∀ A B, (∀ e ∈ P A B, G.adj e.1 e.2) ∧ ∀ D : Edges V, Covers G A B (D ∪ P A B)) ∧
      mean q (r/q) (fun A B => ((P A B).card:ℝ)) ≤ 8*((Fintype.card V:ℝ)*q^2/r) := by
  choose P cost adj fit using buy G
  refine ⟨P,fun A B => ⟨adj A B,?_⟩,?_⟩
  · intro D x hx y hy n w far
    exact (fit A B x hx y hy n w far).lift (Upper.mono subset_union_right)
  apply le_trans _ ((bill G hq hq' hr hr').trans (scale_bound (by positivity) hq hq' hr hr' h))
  apply Promote.mono hq.le hq'
  intro A _
  apply Promote.mono (by positivity) ((div_le_one hq).mpr hr'.le)
  intro B _
  dsimp only
  exact_mod_cast cost A B
end Zero31
end
