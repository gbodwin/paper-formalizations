import Spanning.CliqueOrder

namespace Spanning.Lower

/-- A test rectangle. The A rows and B columns lie in the first clique.
Each D column is its exchange partner in the other clique. -/
structure Frame (n r : ℕ) where
  S : Finset (Vertex n)
  A : Fin r → Vertex n
  B : Fin r → Vertex n
  D : Fin r → Vertex n
  ai : Function.Injective A
  bi : Function.Injective B
  di : Function.Injective D
  ab : ∀ i j, A i ≠ B j
  am : ∀ i, A i ∈ S
  bm : ∀ i, B i ∈ S
  dm : ∀ i, D i ∉ S

abbrev Cell (r : ℕ) := Fin r × Fin r

namespace Frame
open Finset
variable {n r : ℕ}

def make (h : 4*r ≤ n) : Frame n r where
  S := univ.filter fun v => v.val < n/2
  A i := ⟨i.val,by omega⟩
  B i := ⟨r+i.val,by omega⟩
  D i := ⟨n/2+i.val,by omega⟩
  ai _ _ e := Fin.ext (congrArg (@Fin.val n) e)
  bi _ _ e := Fin.ext (Nat.add_left_cancel (congrArg Fin.val e))
  di _ _ e := Fin.ext (Nat.add_left_cancel (congrArg Fin.val e))
  ab i j e := by
    have a : i.val = r+j.val := congrArg Fin.val e
    omega
  am i := mem_filter.mpr ⟨mem_univ _,by dsimp; omega⟩
  bm i := mem_filter.mpr ⟨mem_univ _,by dsimp; omega⟩
  dm i e := by
    have a : n/2+i.val < n/2 := (mem_filter.mp e).2
    omega

variable (F : Frame n r) (σ : Labels n)

def switch (j : Fin r) : Labels n := (Equiv.swap (F.B j) (F.D j)).trans σ

theorem invol (j : Fin r) : F.switch (F.switch σ j) j = σ := by
  ext v
  simp [switch]

theorem anchor (i j : Fin r) : F.switch σ j (F.A i) = σ (F.A i) := by
  have ne : F.A i ≠ F.D j := fun e => F.dm j (e ▸ F.am i)
  simp only [switch,Equiv.trans_apply,Equiv.swap_apply_of_ne_of_ne (F.ab i j) ne]

theorem column (j : Fin r) : F.switch σ j (F.B j) = σ (F.D j) := by
  simp [switch]

theorem other {l j : Fin r} (h : l ≠ j) :
    F.switch σ j (F.B l) = σ (F.B l) := by
  have ne : F.B l ≠ F.D j := fun e => F.dm j (e ▸ F.bm l)
  simp only [switch,Equiv.trans_apply,
    Equiv.swap_apply_of_ne_of_ne (fun e => h (F.bi e)) ne]

theorem unseen {u : Vertex n} {j : Fin r} (b : σ (F.B j) ≠ u) (d : σ (F.D j) ≠ u) :
    (F.switch σ j).symm u = σ.symm u := by
  have a : σ.symm u ≠ F.B j := fun e => b (by rw [← e,Equiv.apply_symm_apply])
  have c : σ.symm u ≠ F.D j := fun e => d (by rw [← e,Equiv.apply_symm_apply])
  simp [switch,Equiv.swap_apply_of_ne_of_ne a c]

noncomputable def base := ordered F.S σ

noncomputable def test (z : Cell r) :=
  plant (F.base σ) (half F.S σ) rfl (σ (F.A z.1)) (σ (F.D z.2))

theorem split (z : Cell r) :
    (σ (F.A z.1),σ (F.D z.2)) ∈ pairs (half F.S σ) :=
  mem_product.mpr ⟨mem_image_of_mem _ (F.am _),mem_sdiff.mpr ⟨mem_univ _,by
    rintro h
    obtain ⟨v,hv,e⟩ := mem_image.mp h
    exact F.dm z.2 (σ.injective e ▸ hv)⟩⟩

theorem inner (z w : Cell r) :
    key (σ (F.A z.1)) (σ (F.B z.2)) ∈ (F.test σ w).graph := by
  have h : key (σ (F.A z.1)) (σ (F.B z.2)) ∈ cliqueGraph (half F.S σ) := by
    rw [clique_key,half_side,half_side,Equiv.symm_apply_apply,Equiv.symm_apply_apply]
    exact ⟨fun e => F.ab _ _ (σ.injective e),by simp [side,F.am,F.bm]⟩
  obtain ⟨a,b⟩ := (mem_filter.mp h).2
  exact mem_filter.mpr ⟨mem_univ _,a,Or.inl b⟩

end Frame
end Spanning.Lower
