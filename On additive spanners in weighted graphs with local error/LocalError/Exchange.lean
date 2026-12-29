import LocalError.Bernoulli

namespace LocalError.Bernoulli
open Finset Function
variable {V : Type} [Fintype V] [DecidableEq V] {t : ℕ}
  {A : Finset V} {B : Finset (Fin t)} {x y : V} {f : V → Fin t}

/-- A witness set for an event which remains true if its witnesses are kept. -/
def Protected (S : Finset (V → Fin t)) (B : Finset (Fin t)) (cap k : ℕ) : Prop :=
  S ⊆ accepts V B cap ∧ ∀ f ∈ S, ∃ C ⊆ roots B f, C.card ≤ k ∧
    ∀ g ∈ accepts V B cap, C ⊆ roots B g → g ∈ S

def hits (S : Finset (V → Fin t)) (B : Finset (Fin t)) (A : Finset V) :=
  S.filter fun f => ¬Disjoint A (roots B f)

omit [DecidableEq V] in
theorem root_mem : x ∈ roots B f ↔ f x ∈ B := by simp [roots]

theorem addRoot (_hx : x ∈ A) (h : Disjoint A (roots B f)) {b} (hb : b ∈ B) :
    roots B (update f x b) = insert x (roots B f) ∧
    ∀ z ∈ A, z ∈ roots B (update f x b) ↔ z = x := by
  have he : roots B (update f x b) = insert x (roots B f) := by
    ext z
    by_cases hz : z = x
    · simp [hz,root_mem,hb]
    · simp [root_mem,hz,update_of_ne]
  refine ⟨he,fun z hz => ?_⟩
  rw [he,mem_insert,or_iff_left (disjoint_left.mp h hz)]

theorem switchRoot (hx : x ∈ A) (h : Disjoint A (roots B f)) (hy : y ∈ roots B f) :
    roots B (f ∘ Equiv.swap x y) = insert x ((roots B f).erase y) ∧
    ∀ z ∈ A, z ∈ roots B (f ∘ Equiv.swap x y) ↔ z = x := by
  have hnx := disjoint_left.mp h hx
  have hne : y ≠ x := fun he => hnx (he ▸ hy)
  have he : roots B (f ∘ Equiv.swap x y) = insert x ((roots B f).erase y) := by
    ext z
    by_cases hz : z = x
    · subst z
      simp [root_mem,root_mem.mp hy]
    by_cases hz' : z = y
    · subst z
      simp [root_mem,hne,mt root_mem.mpr hnx]
    simp [root_mem,hz,hz',Equiv.swap_apply_of_ne_of_ne]
  refine ⟨he,fun z hz => ?_⟩
  rw [he,mem_insert,or_iff_left (show z ∉ (roots B f).erase y from
    fun hm => disjoint_left.mp h hz (mem_of_mem_erase hm))]

variable {S : Finset (V → Fin t)} {cap k : ℕ}

theorem Protected.spare (h : Protected S B cap k) (A : Finset V)
    (D : Finset (V → Fin t)) (hd : D ⊆ S) (hm : ∀ f ∈ D, Disjoint A (roots B f))
    (hs : ∀ f ∈ D, (roots B f).card < cap) :
    D.card * (A.card * B.card) ≤ (hits S B A).card * t := by
  let F := fun u : (V → Fin t) × V × Fin t => (update u.1 u.2.1 u.2.2, u.1 u.2.1)
  have main : (D ×ˢ (A ×ˢ B)).card ≤ (hits S B A ×ˢ (univ : Finset (Fin t))).card := by
    apply card_le_card_of_injOn F
    · rintro ⟨f,x,b⟩ hu
      obtain ⟨hf,hxb⟩ := mem_product.mp hu
      obtain ⟨hx,hb⟩ := mem_product.mp hxb
      obtain ⟨C,hC,_,hg⟩ := h.2 f (hd hf)
      obtain ⟨he,hh⟩ := addRoot hx (hm f hf) hb
      have hc : (roots B (update f x b)).card ≤ cap := by
        rw [he,card_insert_of_notMem (disjoint_left.mp (hm f hf) hx)]
        exact hs f hf
      exact mem_product.mpr ⟨mem_filter.mpr ⟨hg _ (mem_filter.mpr ⟨mem_univ _,hc⟩)
        (he.symm ▸ hC.trans (subset_insert _ _)),
        fun hr => disjoint_left.mp hr hx ((hh x hx).mpr rfl)⟩,mem_univ _⟩
    · rintro ⟨f,x,b⟩ hu ⟨g,y,c⟩ hv he
      obtain ⟨hf,hxb⟩ := mem_product.mp hu
      obtain ⟨hx,hb⟩ := mem_product.mp hxb
      obtain ⟨hg,hyc⟩ := mem_product.mp hv
      obtain ⟨hy,hc⟩ := mem_product.mp hyc
      obtain ⟨he,hv⟩ := Prod.mk.inj he
      change update f x b = update g y c at he
      have hm' := ((addRoot hx (hm f hf) hb).2 x hx).mpr rfl
      rw [he] at hm'
      have hxy := ((addRoot hy (hm g hg) hc).2 x hx).mp hm'
      change x = y at hxy
      subst y
      have hbc : b = c := by simpa using congrFun he x
      have hfg : f = g := by
        calc
          f = update (update f x b) x (f x) := by simp
          _ = update (update g x c) x (g x) := by rw [he,show f x = g x from hv]
          _ = g := by simp
      rw [hfg,hbc]
  simpa using main


theorem Protected.full (h : Protected S B cap k) (A : Finset V)
    (D : Finset (V → Fin t)) (hd : D ⊆ S) (hm : ∀ f ∈ D, Disjoint A (roots B f))
    (hs : ∀ f ∈ D, (roots B f).card = cap) :
    D.card * (A.card * (cap-k)) ≤ (hits S B A).card * Fintype.card V := by
  classical
  choose! C hc hk hg using h.2
  let Y := fun f => roots B f \ C f
  let L := D.sigma (fun f => A ×ˢ Y f)
  have lower : D.card * (A.card * (cap-k)) ≤ L.card := by
    rw [← smul_eq_mul,← sum_const,show L = D.sigma _ from rfl,card_sigma]
    refine sum_le_sum (fun f hf => ?_)
    rw [card_product]
    exact Nat.mul_le_mul_left _ ((show cap - k ≤ (roots B f).card - (C f).card by have := hs f hf; have := hk f (hd hf); omega).trans
      (le_card_sdiff (C f) (roots B f)))
  let F := fun u : (Σ _f : V → Fin t, V × V) => (u.1 ∘ Equiv.swap u.2.1 u.2.2, u.2.2)
  have main : L.card ≤ (hits S B A ×ˢ (univ : Finset V)).card := by
    apply card_le_card_of_injOn F
    · rintro ⟨f,x,y⟩ hu
      obtain ⟨hf,hxy⟩ := mem_sigma.mp hu
      obtain ⟨hx,hy⟩ := mem_product.mp hxy
      obtain ⟨hy',hn⟩ := mem_sdiff.mp hy
      obtain ⟨he,hh⟩ := switchRoot hx (hm f hf) hy'
      change roots B (f ∘ Equiv.swap x y) = insert x ((roots B f).erase y) at he
      have hsize : (roots B (f ∘ Equiv.swap x y)).card ≤ cap := by
        rw [he]
        apply card_insert_le _ _ |>.trans
        rw [card_erase_add_one hy',hs f hf]
      have sub : C f ⊆ roots B (f ∘ Equiv.swap x y) := by
        rw [he]
        intro z hz
        exact mem_insert_of_mem (mem_erase.mpr
          ⟨fun e => hn (show y ∈ C f from e ▸ hz),hc f (hd hf) hz⟩)
      exact mem_product.mpr ⟨mem_filter.mpr ⟨hg f (hd hf) _
        (mem_filter.mpr ⟨mem_univ _,hsize⟩) sub,
        fun hr => disjoint_left.mp hr hx ((hh x hx).mpr rfl)⟩,mem_univ _⟩
    · rintro ⟨f,x,y⟩ hu ⟨g,z,b⟩ hv he
      obtain ⟨hf,hxy⟩ := mem_sigma.mp hu
      obtain ⟨hx,hy⟩ := mem_product.mp hxy
      obtain ⟨hg,hzb⟩ := mem_sigma.mp hv
      obtain ⟨hz,hb⟩ := mem_product.mp hzb
      obtain ⟨he,ey⟩ := Prod.mk.inj he
      change y = b at ey
      subst b
      change f ∘ Equiv.swap x y = g ∘ Equiv.swap z y at he
      have hu' := ((switchRoot hx (hm f hf) (mem_sdiff.mp hy).1).2 x hx).mpr rfl
      change x ∈ roots B (f ∘ Equiv.swap x y) at hu'
      rw [he] at hu'
      have hxz : x = z := ((switchRoot hz (hm g hg) (mem_sdiff.mp hb).1).2 x hx).mp hu'
      subst z
      have hfg : f = g := by
        funext v
        simpa using congrFun he (Equiv.swap x y v)
      rw [hfg]
  exact lower.trans (by simpa using main)

end LocalError.Bernoulli
