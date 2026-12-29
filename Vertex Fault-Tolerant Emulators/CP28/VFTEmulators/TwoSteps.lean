import VFTEmulators.ShortCounter
namespace VFTEmulators.Chrono
open Finset VFTEmulators.Inter Live Length
open scoped Classical ENNReal
noncomputable section
variable {V : Type} [DecidableEq V] [Fintype V]
  {k f b d : ℕ} {h : List (Sym2 V)} {G H : Graph V} {W : Sym2 V → ℝ≥0∞}
  {x y z : V} {F : Finset V}

omit [DecidableEq V] [Fintype V] in
theorem orient_force {e : Sym2 V} (eq : e = s(x,y))
    (far : forces G H (undirected W) f (2*k-1) (orientation e).1 (orientation e).2 F) :
    forces G H (undirected W) f (2*k-1) x y F := by
  rcases Sym2.eq_iff.mp ((orient_eq e).trans eq) with u|u
  · rwa [u.1,u.2] at far
  rw [u.1,u.2] at far
  obtain ⟨a,c,l,g⟩ := far
  refine ⟨a,l,c,?_⟩
  rw [cost_swap,show undirected W x y = undirected W y x from congrArg W Sym2.eq_swap]
  exact g

theorem common (hk : 2 ≤ k) (old : s(y,z) ∈ h) (safe : z ∉ F)
    (cheap : ∀ u v, s(u,v) ∈ h → Adj G u v ∧ Adj H u v ∧ W s(u,v) ≤ W s(x,y))
    (far : forces G H (undirected W) f (2*k-1) x y F) :
    (localWords h b 1 (x,z)).card ≤ f := by
  obtain ⟨sz,hx,hy,forced⟩ := far
  let key := fun a => (⟨[x,a,z],rfl⟩ : List.Vector V (1+2))
  let c := W s(x,y)
  let w := undirected W
  have step (u v : V) (hu : u ∉ F) (hv : v ∉ F) (m : s(u,v) ∈ h) :
      cost G H w F u v ≤ c := by
    obtain ⟨g,h,l⟩ := cheap u v m
    exact (edge _ hu hv h).trans ((edge w hu hv g).trans l)
  have sub : localWords h b 1 (x,z) ⊆ F.image key := by
    rintro ⟨l,len⟩ m
    obtain ⟨_,head,last,path,_⟩ := mem_filter.mp m
    obtain ⟨u,l,rfl⟩ := List.exists_cons_of_ne_nil (show l ≠ [] by intro h;simp [h] at len)
    obtain ⟨a,l,rfl⟩ := List.exists_cons_of_ne_nil (show l ≠ [] by intro h;simp [h] at len)
    obtain ⟨v,rfl⟩ := List.length_eq_one_iff.mp (show l.length = 1 by simpa using len)
    change (u::a::[v]).head? = some x at head
    change (u::a::[v]).getLast? = some z at last
    simp at head last
    subst u v
    refine mem_image.mpr ⟨a,?_,rfl⟩
    by_contra out
    obtain ⟨g,t⟩ := List.isChain_cons_cons.mp path
    have m1 := step x a hx out (List.mem_toFinset.mp g.2)
    have m2 := step a z out safe (List.mem_toFinset.mp (List.isChain_cons_cons.mp t).1.2)
    have m3 := step z y safe hy (by rw [Sym2.eq_swap];exact old)
    have a3 : (3:ℝ≥0∞) ≤ ↑(2*k-1 : ℕ) := by exact_mod_cast (by omega : 3 ≤ 2*k-1)
    apply forced.not_ge
    calc
      _ ≤ c + (c + c) := (tri H _ F x a y).trans
        (add_le_add m1 ((tri H _ F a z y).trans (add_le_add m2 m3)))
      _ = 3*c := by ring
      _ ≤ _ := mul_le_mul' a3 le_rfl
  exact (card_le_card sub).trans (card_image_le.trans sz)
end
end VFTEmulators.Chrono
