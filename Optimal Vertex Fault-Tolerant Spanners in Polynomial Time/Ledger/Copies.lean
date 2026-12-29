import Ledger.Hard
noncomputable section
namespace PolynomialVFT.Ledger
open SimpleGraph Finset VFTSpanners
attribute [local instance] Classical.propDecidable
variable {V : Type} [DecidableEq V] {t f r n m A B : ℕ}

def copies (J : SimpleGraph V) (r : ℕ) : SimpleGraph (V × Fin r) := J.comap Prod.fst

def others (x : V × Fin r) := (univ.erase x.2).image (fun j => (x.1,j))

theorem force_copies {J : SimpleGraph V} (hr : 2*(r-1) ≤ f) (h : rigid J t) :
    forced (copies J r) t f := by
  intro x y hxy
  have ha : J.Adj x.1 y.1 := hxy
  have hne := ha.ne
  have ho (a : V × Fin r) : (others a).card ≤ r-1 :=
    card_image_le.trans (by simp)
  have hm (a b : V × Fin r) : a ∈ others b ↔ a.1 = b.1 ∧ a.2 ≠ b.2 := by
    simp [others,Prod.ext_iff]
    grind
  refine ⟨others x ∪ others y,(card_union_le _ _).trans
    ((Nat.add_le_add (ho x) (ho y)).trans (by omega)),by simp [hm,hne],by simp [hm,hne.symm],?_⟩
  intro p hp hl
  have unique (a : V × Fin r) (hu : a ∈ p.support) :
      (a.1 = x.1 → a = x) ∧ (a.1 = y.1 → a = y) := by
    have hh := hp a hu
    simp only [mem_union,hm] at hh
    simp only [Prod.ext_iff]
    grind
  let g : copies J r →g J := ⟨Prod.fst,fun {_ _} he => he⟩
  have he := h x.1 y.1 ha (p.map g) (by simpa)
  rw [Walk.edges_map] at he
  obtain ⟨e,he',hh⟩ := List.mem_map.mp he
  have heq : e = s(x,y) := by
    induction e using Sym2.ind with
    | _ u v =>
      have hu := unique u (p.fst_mem_support_of_mem_edges he')
      have hv := unique v (p.snd_mem_support_of_mem_edges he')
      change s(u.1,v.1) = s(x.1,y.1) at hh
      rw [Sym2.eq_iff] at hh ⊢
      exact hh.imp (fun a => ⟨hu.1 a.1,hv.2 a.2⟩) (fun a => ⟨hu.2 a.1,hv.1 a.2⟩)
  exact heq ▸ he'

variable [Fintype V]

omit [DecidableEq V] in
theorem count_copies (J : SimpleGraph V) (r : ℕ) :
    J.edgeFinset.card*r^2 ≤ (copies J r).edgeFinset.card := by
  have repr (e : J.edgeFinset) : ∃ a b, e.val = s(a,b) := by
    generalize e.val = d
    exact Sym2.ind (fun a b => ⟨a,b,rfl⟩) d
  choose a b hab using repr
  have adj (e : J.edgeFinset) : J.Adj (a e) (b e) :=
    (mem_edgeSet J).mp (hab e ▸ mem_edgeFinset.mp e.property)
  let F : (J.edgeFinset × Fin r × Fin r) → (copies J r).edgeFinset :=
    fun ⟨e,i,j⟩ => ⟨s((a e,i),(b e,j)),mem_edgeFinset.mpr ((mem_edgeSet _).mpr
      (show (copies J r).Adj (a e,i) (b e,j) from adj e))⟩
  have hin : Function.Injective F := by
    rintro ⟨e,i,j⟩ ⟨d,k,l⟩ he
    have eq : e = d := by
      apply Subtype.ext
      rw [hab e,hab d]
      exact congrArg (fun w => Sym2.map Prod.fst w.val) he
    subst d
    have hh : s((a e,i),(b e,j)) = s((a e,k),(b e,l)) := congrArg Subtype.val he
    simp only [Sym2.eq_iff,Prod.mk.injEq,(adj e).ne] at hh
    simp only [Prod.mk.injEq]
    tauto
  simpa only [Fintype.card_prod,Fintype.card_coe,Fintype.card_fin,pow_two] using Fintype.card_le_of_injective _ hin

/-- An n-vertex lower witness from a retained high-girth subgraph. The
constant A bounds its vertex count on the n/f scale. -/
theorem compare {J : SimpleGraph V} (ht : rigid J t) (ha : 2 ≤ A)
    (hs : Fintype.card V ≤ n) (hn : f*Fintype.card V ≤ A*n)
    (hm : m ≤ B*f^2*J.edgeFinset.card) : competitive n t f m (B*(2*A)^2) := by
  let r := max 1 (f/A)
  have hr : 2*(r-1) ≤ f := by
    have hh := Nat.mul_div_le f A
    unfold r
    have : 2*(f/A) ≤ f := (Nat.mul_le_mul_right _ ha).trans hh
    omega
  have hn' : Fintype.card (V × Fin r) ≤ n := by
    rw [Fintype.card_prod,Fintype.card_fin]
    unfold r
    by_cases h : f/A ≤ 1
    · rwa [max_eq_left h,mul_one]
    rw [max_eq_right (le_of_not_ge h)]
    apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < A)
    nlinarith only [hn,Nat.mul_le_mul_right (Fintype.card V) (Nat.mul_div_le f A)]
  have hh : f ≤ (2*A)*r := by
    have h := Nat.lt_mul_div_succ f (by omega : 0 < A)
    have he : f/A+1 ≤ 2*r := by unfold r;omega
    nlinarith only [h,Nat.mul_le_mul_left A he]
  apply witness (force_copies hr ht) hn'
  refine hm.trans ((Nat.mul_le_mul_right _ (Nat.mul_le_mul_left B
    (Nat.pow_le_pow_left hh 2))).trans ?_)
  refine le_trans ?_ (Nat.mul_le_mul_left _ (count_copies J r))
  exact le_of_eq (by ring)

end PolynomialVFT.Ledger
