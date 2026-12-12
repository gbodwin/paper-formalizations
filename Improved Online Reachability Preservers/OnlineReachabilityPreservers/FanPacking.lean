import OnlineReachabilityPreservers.FanOutput

/-! At cutoff six, only seven-bridges attached to a directed triangle matter. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Detour
open Finset
local notation "Before" => SourceAudit.BeforeIn
variable {I V : Type*} [LinearOrder I] [DecidableEq V] {rows : I → List V} {r : ℕ}

/-- A matching counts bridges with disjoint sets of rows outside the
given triangle. The two non-river triangle rows may be reused freely. -/
def TrianglePackingBound (rows : I → List V) (r : ℕ) : Prop :=
  ∀ ⦃i x y a⦄, Before rows i x y → Route rows y x a → a.Nodup → a.length = 2 →
    (∀ j ∈ a, j < i) →
    ¬ ∃ g : Fin (r+1) → Bridge (Before rows) 5,
      (∀ l, (g l).river = i ∧ (g l).vertex 0 = x ∧ (g l).vertex (Fin.last 6) = y ∧
        (g l).arc (Fin.last 5) ∈ a) ∧
      ∀ l m, l ≠ m → ∀ u v, (g l).arc u = (g m).arc v → (g l).arc u ∈ a

theorem greedy_rows {α J : Type*} [DecidableEq J] (w : ℕ) (S : α → Finset J) (ok : α → Prop)
    (size : ∀ b, ok b → (S b).card ≤ w)
    (pick : ∀ F : Finset J, F.card ≤ w*r → ∃ b, ok b ∧ Disjoint (S b) F)
    (n : ℕ) (le : n ≤ r+1) :
    ∃ g : Fin n → α, (∀ l, ok (g l)) ∧ ∀ l m, l ≠ m → Disjoint (S (g l)) (S (g m)) := by
  induction n with
  | zero => exact ⟨Fin.elim0,fun l => Fin.elim0 l,fun l => Fin.elim0 l⟩
  | succ n ih =>
    obtain ⟨g,valid,pair⟩ := ih (by omega)
    let F := univ.biUnion (fun l => S (g l))
    have bound : F.card ≤ w*r := by
      refine card_biUnion_le.trans ?_
      have lim := sum_le_sum (s := univ) (fun l _ => size (g l) (valid l))
      rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at lim
      exact lim.trans (by rw [mul_comm]; exact Nat.mul_le_mul_left _ (by omega))
    obtain ⟨b,hb,dis⟩ := pick F bound
    have sep (l) : Disjoint (S b) (S (g l)) :=
      dis.mono_right (fun _ m => mem_biUnion.mpr ⟨l,mem_univ _,m⟩)
    refine ⟨Fin.cons b g,?_,?_⟩
    · intro l
      cases l using Fin.cases with
      | zero => exact hb
      | succ l => simpa using valid l
    intro l m diff
    cases l using Fin.cases <;> cases m using Fin.cases
    · exact (diff rfl).elim
    · simpa using sep _
    · simpa using (sep _).symm
    · simp only [Fin.cons_succ]
      exact pair _ _ (fun eq => diff (congrArg Fin.succ eq))

theorem TrianglePackingBound.cover (bound : TrianglePackingBound rows r) :
    CycleCover rows 6 2 (5*r+1) := by
  classical
  intro i x y a step route nd le early
  by_cases two : a.length = 2
  · let S (b : Bridge (Before rows) 5) := (univ.image b.arc) \ a.toFinset
    let ok (b : Bridge (Before rows) 5) := b.river = i ∧ b.vertex 0 = x ∧
      b.vertex (Fin.last 6) = y ∧ b.arc (Fin.last 5) ∈ a
    have size (b) (hb : ok b) : (S b).card ≤ 5 := by
      have hit : b.arc (Fin.last 5) ∈ univ.image b.arc := mem_image_of_mem _ (mem_univ _)
      have sub : S b ⊆ (univ.image b.arc).erase (b.arc (Fin.last 5)) := by
        intro j m
        obtain ⟨on,out⟩ := mem_sdiff.mp m
        exact mem_erase.mpr ⟨fun eq => out (eq.symm ▸ List.mem_toFinset.mpr hb.2.2.2),on⟩
      have c := card_le_card sub
      rw [card_erase_of_mem hit] at c
      have upper : (univ.image b.arc).card ≤ 6 := card_image_le.trans (by simp)
      omega
    by_contra fail
    have pick (F : Finset I) (small : F.card ≤ 5*r) :
        ∃ b, ok b ∧ Disjoint (S b) F := by
      by_contra none
      let E := (F.erase i) \ a.toFinset
      have low : E.card ≤ F.card := (card_le_card sdiff_subset).trans (card_le_card (erase_subset ..))
      apply fail
      refine ⟨E,by omega,fun m => notMem_erase _ _ (mem_sdiff.mp m).1,
        fun j m n => (mem_sdiff.mp n).2 (List.mem_toFinset.mpr m),?_⟩
      intro d lo hi b river start last final
      have eq : d = 5 := by omega
      subst d
      by_contra miss
      apply none
      refine ⟨b,⟨river,start,last,final⟩,disjoint_left.mpr ?_⟩
      intro j m present
      obtain ⟨on,out⟩ := mem_sdiff.mp m
      obtain ⟨q,_,rfl⟩ := mem_image.mp on
      exact miss ⟨q,mem_sdiff.mpr ⟨mem_erase.mpr ⟨by rw [← river]; exact (b.river_ne_arc q).symm,
        present⟩,out⟩⟩
    obtain ⟨g,valid,pair⟩ := greedy_rows 5 S ok size pick (r+1) le_rfl
    apply bound step route nd two early
    refine ⟨g,valid,?_⟩
    intro l m diff u v eq
    by_contra out
    have mem : (g l).arc u ∉ a.toFinset := fun e => out (List.mem_toFinset.mp e)
    exact disjoint_left.mp (pair l m diff)
      (mem_sdiff.mpr ⟨mem_image_of_mem _ (mem_univ u),mem⟩)
      (mem_sdiff.mpr ⟨mem_image.mpr ⟨v,mem_univ _,eq.symm⟩,mem⟩)
  refine ⟨∅,by simp,by simp,by simp,?_⟩
  intro d lo hi
  omega

end OnlineReachabilityPreservers.Detour
