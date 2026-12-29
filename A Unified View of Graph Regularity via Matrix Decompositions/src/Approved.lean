import Heavy
noncomputable section
open scoped Classical
open Finset
namespace GraphRegularity.Algorithmic
open Learn Appendix Quad GraphRegularity.Positive
variable {V : Type} [Fintype V] [Nonempty V]
variable {Q : Mat V → Cut V} {κ : ℕ} {A : Mat V} {τ B : ℝ} {d : V → ℝ} {s : ℕ}

theorem short_list (vec : ∀ M : Mat V, VectorEstimate M)
    (hk : 0 < κ) (hq : Oracle.Guarantee Q κ) (ht : 0 < τ)
    (hs : 0 < s) (h : Pseudo A d s B) (hb : B ≤ Real.sqrt s * τ / 2) :
    (decompose Q κ A τ).len ≤ 4*(L κ)^2*s := by
  have hl : 0 < L κ := by unfold L H; positivity
  have hp := norm_prob (fun i => (h.1 i).le) (positive_mass h.1)
  apply length_of_gain A τ Q _ (by positivity : 0 < 4*(L κ)^2*s) hp
  intro z hz bad
  let M := had A (trial A τ Q z (4*(L κ)^2*s)).F
  obtain ⟨pos,small⟩ := small_block hz hs hl h hb ht bad
  have w := heavy (vec M) hk hq pos _ small
  exact rewards hz hp (choose_prob M _ _) w

def copyCut (D : Output V) (i : Bool × Fin D.len) :=
  if i.1 then D.mask i.2 else (D.mask i.2).swap
def half (D : Output V) (i : Bool × Fin D.len) := D.coef i.2 / 2

omit [Fintype V] [Nonempty V] in
theorem paired (D : Output V) (p : V × V) :
    sym D.F p = ∑ i, if inside (copyCut D i) p then half D i else 0 := by
  rw [sym,Output.F,Output.F,Fintype.sum_prod_type,Fintype.sum_bool,add_div,sum_div,sum_div]
  apply congrArg₂ (· + ·)
  · apply sum_congr rfl
    intro i _
    simp [copyCut,half,ite_div]
  · apply sum_congr rfl
    intro i _
    simp [copyCut,half,ite_div,inside,and_comm]

omit [Nonempty V] in
theorem half_mass {D : Output V} {b : ℝ} (h : D.Bounded b) (i : Bool × Fin D.len) :
    |half D i| * vol D.e (copyCut D i).1 * vol D.e (copyCut D i).2 ≤ b/2 := by
  obtain ⟨b',i⟩ := i
  cases b' <;> simp [copyCut,half,abs_div] <;> linarith only [h i]

def membership (D : Output V) (v : V) : Label D.len :=
  fun i => ((D.mask i).1 v,(D.mask i).2 v)

omit [Nonempty V] in
theorem occupied (D : Output V) :
    (univ.image (membership D)).card ≤ min (Fintype.card V) (4^D.len) := by
  rw [← label_card]
  exact le_min (card_image_le.trans_eq card_univ) (card_le_univ _)

omit [Nonempty V] in
theorem block_error (G : Graph V) (D : Output V) (hd : ∀ i, 0 < D.e i)
    {E : ℝ} (err : ∀ C, |rect (D.R G.adj) C| ≤ E) :
    let Y := G.coarse (membership D) hd
    ConstantOn (membership D) Y ∧ ∀ C, |rect (G.adj - Y.adj) C| ≤ 2*E := by
  let f := membership D
  have hf (p q : V × V) (hp : f p.1 = f q.1) (hq : f p.2 = f q.2) : D.F p = D.F q := by
    apply sum_congr rfl
    intro i _
    have hu : (D.mask i).1 p.1 = (D.mask i).1 q.1 := congrArg Prod.fst (congrFun hp i)
    have hv : (D.mask i).2 p.2 = (D.mask i).2 q.2 := congrArg Prod.snd (congrFun hq i)
    rw [inside,inside,hu,hv]
  refine ⟨coarse_constant G f hd,fun C => ?_⟩
  let R := G.adj - full D.e D.F
  change |rect (G.adj - full D.e (averaged G.adj D.e f)) C| ≤ _
  rw [average_identity G.adj f hd hf,rect_sub,transfer R f hd C,two_mul]
  obtain ⟨B,hB⟩ := round_two R (fun v => frac D.e f C.1 (f v)) (fun v => frac D.e f C.2 (f v))
    (fun v => frac_bounds f hd C.1 _) (fun v => frac_bounds f hd C.2 _)
  exact (abs_sub _ _).trans (add_le_add (err C) (hB.trans (err B)))

theorem signed_and_weak (G : Graph V) (vec : ∀ M : Mat V, VectorEstimate M)
    (hk : 0 < κ) (hq : Oracle.Guarantee Q κ) (ht : 0 < τ)
    (hs : 0 < s) (h : Pseudo G.adj d s B) (hb : B ≤ Real.sqrt s * τ / 2) :
    let D := decompose Q κ G.adj τ
    let M := sym D.F
    let f := membership D
    Fintype.card (Bool × Fin D.len) ≤ 2 * (4*(L κ)^2*s) ∧
    (∀ p, M p = ∑ i, if inside (copyCut D i) p then half D i else 0) ∧
    (∀ i, |half D i| * vol D.e (copyCut D i).1 * vol D.e (copyCut D i).2 ≤
      max τ (norm₁ G.adj)/2) ∧
    (∀ p, M p.swap = M p) ∧ (∀ C, |rect (G.adj - full D.e M) C| ≤ κ * (2*τ)) ∧
    (univ.image f).card ≤ min (Fintype.card V) (4^D.len) ∧
    ∃ hd : ∀ i, 0 < D.e i, ConstantOn f (G.coarse f hd) ∧
      ∀ C, |rect (G.adj - (G.coarse f hd).adj) C| ≤ 4*κ*τ := by
  intro D M f
  obtain ⟨hd,_,_,massBound,err,_⟩ := Quad.output G.adj ht hq
  refine ⟨?_,paired D,half_mass massBound,?_,sym_error G D.e D.F err,occupied D,hd,?_⟩
  · simpa [Fintype.card_prod,D] using Nat.mul_le_mul_left 2 (short_list vec hk hq ht hs h hb)
  · intro p
    simp [M,sym,add_comm]
  · have e := block_error G D hd err
    exact ⟨e.1,fun C => (e.2 C).trans_eq (by ring)⟩

end GraphRegularity.Algorithmic
