import VFTEmulators.ThreeProjection

namespace VFTEmulators
open Finset
open scoped ENNReal
noncomputable section
variable {V : Type*} [DecidableEq V] {G : Graph V} {m f : ℕ}
  {H : Graph (Copies V m)} {x y : Copies V m}

omit [DecidableEq V] in
theorem tag_sum (E : Graph (Copies V m)) :
    ∑ p : Fin m × Fin m, (tagged E p.1 p.2).card ≤ E.card * (4*m) := by
  calc
    _ = ∑ p : Fin m × Fin m, ∑ h ∈ E,
        if p.1 ∈ indices h ∨ p.2 ∈ indices h then 1 else 0 := by
      apply sum_congr rfl
      intro p _
      rw [tagged,card_eq_sum_ones,sum_filter]
    _ = ∑ h ∈ E, ∑ p : Fin m × Fin m,
        if p.1 ∈ indices h ∨ p.2 ∈ indices h then 1 else 0 := sum_comm
    _ ≤ _ := by
      apply sum_le_card_nsmul
      intro h _
      rw [← sum_filter,← card_eq_sum_ones]
      have hcard : (indices h).card ≤ 2 := (card_insert_le ..).trans (by simp)
      have sub : (univ.filter fun p : Fin m × Fin m => p.1 ∈ indices h ∨ p.2 ∈ indices h) ⊆
          (indices h ×ˢ univ) ∪ (univ ×ˢ indices h) := by
        intro p hp
        simpa using hp
      apply (card_le_card sub).trans
      apply (card_union_le ..).trans
      rw [card_product,card_product,card_univ,Fintype.card_fin]
      nlinarith

variable [Fintype V]

theorem tag_or_own (hg : girthAbove G 3) (h : Emulator (blowup G m) H unitW f 3)
    (e : Adj G x.1 y.1) (hf : 3*m ≤ f)
    (small : (tagged (guards G 3 H s(x.1,y.1)) x.2 y.2).card < m) :
    s(x,y) ∈ guards G 3 H s(x.1,y.1) := by
  let E := tagged (guards G 3 H s(x.1,y.1)) x.2 y.2
  let C := (univ : Finset (Fin m)).image fun i => (x.1,i)
  let F := (endpoints E ∪ C) \ {x,y}
  have hc : C.card ≤ m := card_image_le.trans (by simp)
  have he : (endpoints E).card ≤ 2*E.card := endpoints_bound _
  change E.card < m at small
  have hF : F.card ≤ f :=
    (card_le_card sdiff_subset).trans ((card_union_le ..).trans (by omega))
  have hx : x ∉ F := by simp [F]
  have hy : y ∉ F := by simp [F]
  have only : ∀ a ∈ endpoints E ∪ C, a ∉ F → a = x ∨ a = y := by
    intro a ha hn
    by_contra hh
    exact hn (mem_sdiff.mpr ⟨ha,by simpa using hh⟩)
  have clone : ∀ a : Copies V m, a ∉ F → a.1 = x.1 → a = x := by
    intro a ha eq
    have mem : a ∈ C := mem_image.mpr ⟨a.2,mem_univ _,Prod.ext eq.symm rfl⟩
    exact (only a (mem_union_right _ mem) ha).resolve_right
      (fun same => e.1 (eq.symm.trans (congrArg Prod.fst same)))
  have d : dist (blowup G m) unitW F x y ≤ 1 :=
    edge unitW hx hy (blowup_adj.mpr e)
  have bound := (h F hF x y hx hy).2.trans ((mul_le_mul' le_rfl d).trans_eq (mul_one _))
  obtain ⟨n,_,hn,S,p,hd⟩ := short_expansion bound
  by_contra miss
  apply (not_le_of_gt (hg _ _ e.2).2)
  refine (project_three p hn (.inl rfl) rfl hd clone ?_).trans (by exact_mod_cast hn)
  intro a b ne af bf hab
  have sub : endpoints E \ {x,y} ⊆ F := sdiff_subset_sdiff subset_union_left Subset.rfl
  have own : s(x,y) ∈ E := remove_others ne hab (fun he => af (sub he)) (fun he => bf (sub he))
  exact miss (mem_filter.mp own).1

theorem block_charges (hg : girthAbove G 3) (h : Emulator (blowup G m) H unitW f 3)
    (e : Sym2 V) (he : e ∈ G) (hf : 3*m ≤ f) (hm : 0 < m) :
    m*m ≤ 5*(guards G 3 H e).card := by
  induction e using Sym2.ind with
  | _ u v =>
    let E := guards G 3 H s(u,v)
    let g := fun p : Fin m × Fin m => s((u,p.1),(v,p.2))
    let A := univ.filter fun p => g p ∈ E
    have ne := (hg u v he).1
    have inj : Function.Injective g := by
      rintro ⟨i,j⟩ ⟨i',j'⟩ eq
      simpa [g,ne] using eq
    have le : A.card ≤ E.card := by
      rw [← card_image_of_injective A inj]
      apply card_le_card
      intro a ha
      obtain ⟨b,hb,rfl⟩ := mem_image.mp ha
      exact (mem_filter.mp hb).2
    have point : ∀ p : Fin m × Fin m, m ≤
        (tagged E p.1 p.2).card + if g p ∈ E then m else 0 := by
      intro p
      split
      · omega
      · rename_i miss
        exact (le_of_not_gt fun sm => miss (tag_or_own (x := (u,p.1)) (y := (v,p.2))
          hg h ⟨ne,he⟩ hf sm)).trans (Nat.le_add_right _ _)
    have tot := sum_le_sum (s := univ) (fun p _ => point p)
    rw [sum_const,card_univ,Fintype.card_prod,Fintype.card_fin,Nat.nsmul_eq_mul,
      sum_add_distrib,← sum_filter,sum_const,Nat.nsmul_eq_mul] at tot
    apply Nat.le_of_mul_le_mul_right _ hm
    refine tot.trans ((Nat.add_le_add (tag_sum E) (Nat.mul_le_mul_right _ le)).trans ?_)
    change E.card*(4*m)+E.card*m ≤ 5*E.card*m
    exact le_of_eq (by ring)

theorem theorem_1_2_reduction (hg : girthAbove G 3)
    (h : Emulator (blowup G m) H unitW f 3) (hf : 3*m ≤ f) (hm : 0 < m) :
    G.card * (m*m) ≤ 15*H.card := by
  have hc := sum_le_sum (s := G) (fun e he => block_charges hg h e he hf hm)
  rw [sum_const,Nat.nsmul_eq_mul,← mul_sum] at hc
  exact hc.trans ((Nat.mul_le_mul_left 5 (guard_sum ..)).trans (le_of_eq (by ring)))

end
end VFTEmulators
