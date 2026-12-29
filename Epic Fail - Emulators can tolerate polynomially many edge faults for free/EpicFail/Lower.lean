import EpicFail.Blocking

noncomputable section
open scoped ENNReal
namespace EpicFail
variable {V : Type*} {E H : Edges V} {w : Weight V} {x y : V}

/-- Infinite cost on the boundary of a vertex set separates it metrically. -/
theorem cut_top (P : V → Prop) (hx : P x) (hy : ¬ P y)
    (h : ∀ a b, P a → ¬ P b → s(a,b) ∈ E → w s(a,b) = ∞) :
    dist E w x y = ∞ := by
  apply top_unique
  apply le_dist
  intro c p
  induction p with
  | nil => contradiction
  | @step a b z c he _ ih =>
    by_cases hb : P b
    · rw [top_unique (ih hb hy)]; simp
    · rw [h a b hx hb he]; simp

variable [DecidableEq V] {f t : ℕ} {F : Edges V}

theorem iso_forces (hh : EFT E H w f t) (hne : x ≠ y) (hw : w s(x,y) ≠ ∞)
    (hv : Valid E f F) (he : s(x,y) ∈ E \ F)
    (iso : ∀ a b, (a = x ∨ a = y) → s(a,b) ∈ E \ F → b = x ∨ b = y) :
    s(x,y) ∈ H := by
  by_contra hn
  have htop : dist H (update (E \ F) w) x y = ∞ := by
    apply cut_top (· = x) rfl (Ne.symm hne)
    intro a b ha hb hab
    subst a
    have hby : b ≠ y := fun h => hn (h ▸ hab)
    apply cut_top (fun v => v = x ∨ v = y) (.inl rfl) (not_or.mpr ⟨hb,hby⟩)
    exact fun u v hu hnv h => (hnv (iso u v hu h)).elim
  have le := (hh F hv.1 hv.2 x y).2
  rw [htop] at le
  exact ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (ne_top_of_le_ne_top hw (direct he))
    (top_unique le)

namespace Bicliques
variable {q d : ℕ} (i : (Fin q × Bool × Fin d) ↪ V)

def edge (p : Fin q × Fin d × Fin d) : Sym2 V :=
  s(i (p.1,false,p.2.1),i (p.1,true,p.2.2))

omit [DecidableEq V] in
theorem edge_inj : Function.Injective (edge i) := by
  rintro ⟨c,x,y⟩ ⟨b,u,v⟩ h
  simp only [edge,Sym2.eq_iff, i.injective.eq_iff, Prod.mk.injEq] at h
  simp_all

def graph : Edges V := Finset.univ.image (edge i)

theorem size : (graph i).card = q * (d*d) := by
  rw [graph, Finset.card_image_of_injective _ (edge_inj i)]
  simp

theorem simple : ∀ x : V, s(x,x) ∉ graph i := by
  intro x h
  obtain ⟨⟨c,a,b⟩,_,eq⟩ := Finset.mem_image.mp h
  simp only [edge, Sym2.eq_iff, or_self] at eq
  have bad := i.injective (eq.1.trans eq.2.symm)
  simp at bad

theorem forced (hf : 2*(d-1) ≤ f) (hh : EFT (graph i) H (fun _ => 1) f t) :
    graph i ⊆ H := by
  intro e he
  obtain ⟨⟨c,a,b⟩,_,rfl⟩ := Finset.mem_image.mp he
  let row := (Finset.univ.erase b).image fun v => edge i (c,a,v)
  let col := (Finset.univ.erase a).image fun u => edge i (c,u,b)
  let F := row ∪ col
  have hv : Valid (graph i) f F := by
    constructor
    · intro z hz
      rcases Finset.mem_union.mp hz with hr|hc
      · obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp hr
        exact Finset.mem_image.mpr ⟨_,Finset.mem_univ _,rfl⟩
      · obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp hc
        exact Finset.mem_image.mpr ⟨_,Finset.mem_univ _,rfl⟩
    · have r : row.card ≤ d-1 := Finset.card_image_le.trans (by simp)
      have s : col.card ≤ d-1 := Finset.card_image_le.trans (by simp)
      exact (Finset.card_union_le row col).trans (by omega)
  have survives : edge i (c,a,b) ∈ graph i \ F := by
    apply Finset.mem_sdiff.mpr
    refine ⟨he,?_⟩
    simp [F,row,col,(edge_inj i).eq_iff]
  refine iso_forces hh (fun h => ?_) ENNReal.one_ne_top hv survives ?_
  · have bad := i.injective h
    simp at bad
  · intro u v hu huv
    obtain ⟨hmem,hn⟩ := Finset.mem_sdiff.mp huv
    obtain ⟨⟨j,l,r⟩,_,eq⟩ := Finset.mem_image.mp hmem
    rw [← eq] at hn
    simp only [edge,Sym2.eq_iff] at eq
    rcases eq with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · simp [i.injective.eq_iff] at hu
      obtain ⟨rfl,rfl⟩ := hu
      right
      by_cases hr : r = b
      · rw [hr]
      · exact (hn (Finset.mem_union_left _ (Finset.mem_image.mpr
          ⟨r,Finset.mem_erase.mpr ⟨hr,Finset.mem_univ _⟩,rfl⟩))).elim
    · simp [i.injective.eq_iff] at hu
      obtain ⟨rfl,rfl⟩ := hu
      left
      by_cases hl : l = a
      · rw [hl]
      · exact (hn (Finset.mem_union_right _ (Finset.mem_image.mpr
          ⟨l,Finset.mem_erase.mpr ⟨hl,Finset.mem_univ _⟩,rfl⟩))).elim

end Bicliques

/-- Theorems 8.1 and 1.7, saturated at n−1. Exact n for every n ≥ 2.
The same simple graph works for all finite stretches, even for shortcuts
outside it and with no regularity or divisibility hypotheses. -/
theorem lower_all (n f : ℕ) (hn : 2 ≤ n) :
    ∃ E : Edges (Fin n), (∀ v, s(v,v) ∉ E) ∧
      n * min f (n-1) ≤ 8 * E.card ∧
      ∀ (t : ℕ) (H : Edges (Fin n)), EFT E H (fun _ => 1) f t →
        E ⊆ H ∧ n * min f (n-1) ≤ 8 * H.card := by
  let d := min (f/2+1) (n/2)
  let q := n/(2*d)
  have hd : 0 < d := by unfold d; omega
  have h2 : 2*d ≤ n := by unfold d; omega
  have hf : 2*(d-1) ≤ f := by unfold d; omega
  have hmin : min f (n-1) ≤ 2*d := by unfold d; omega
  have hq : 1 ≤ q := (Nat.le_div_iff_mul_le (by omega : 0 < 2*d)).mpr (by simpa)
  have hcap : q * (2*d) ≤ n := Nat.div_mul_le_self _ _
  have hlarge : n ≤ 4 * q * d := by
    have hmod := Nat.mod_lt n (show 0 < 2*d by omega)
    have heq : 2*d*q + n % (2*d) = n := Nat.div_add_mod _ _
    have ge : 2*d ≤ 2*d*q := Nat.le_mul_of_pos_right _ hq
    calc
      n ≤ 2*d*q + 2*d*q := by omega
      _ = _ := by ring
  obtain ⟨i⟩ : Nonempty ((Fin q × Bool × Fin d) ↪ Fin n) :=
    Function.Embedding.nonempty_of_card_le (by simpa using hcap)
  have lb : n * min f (n-1) ≤ 8 * (Bicliques.graph i).card := by
    rw [Bicliques.size]
    exact (Nat.mul_le_mul hlarge hmin).trans (by apply le_of_eq; ring)
  refine ⟨_,Bicliques.simple i,lb,?_⟩
  intro t H hh
  have he := Bicliques.forced i hf hh
  exact ⟨he, lb.trans (Nat.mul_le_mul_left _ (Finset.card_le_card he))⟩

theorem theorem_one_seven (n f k : ℕ) (hn : 2 ≤ n) (hf : f < n) :
    ∃ E : Edges (Fin n), (∀ v, s(v,v) ∉ E) ∧
      ∀ H, EFT E H (fun _ => 1) f (2*k-1) → n * f ≤ 8 * H.card := by
  obtain ⟨E,hE,_,h⟩ := lower_all n f hn
  refine ⟨E,hE,fun H hh => ?_⟩
  simpa [min_eq_left (show f ≤ n-1 by omega)] using (h _ H hh).2

end EpicFail
