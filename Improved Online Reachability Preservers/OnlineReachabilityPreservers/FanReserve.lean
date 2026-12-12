import OnlineReachabilityPreservers.DetourHalfOutput

/-! Reserve several alternatives at one incidence before seeing the excluded rows. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Detour
open Finset
local notation "Before" => SourceAudit.BeforeIn
variable {I V : Type*} [DecidableEq I] [DecidableEq V] {rows : I → List V}

omit [DecidableEq I] in
theorem Guarded.restrict_rows {x y : V} {a : List I} {G : I → V → Prop}
    (path : Guarded rows G x y a) (H : I → Prop) (on : ∀ j ∈ a, H j) :
    Guarded rows (fun j v => H j ∧ G j v) x y a := by
  induction path with
  | nil => exact .nil _
  | cons step _ ih =>
    exact .cons ⟨step.1,on _ (by simp),step.2⟩ (ih (fun j m => on j (List.mem_cons_of_mem _ m)))

/-- The chosen row and vertex sets serve all surviving returns simultaneously.
At each stage take the earliest landing avoiding previously reserved rows.
If a forbidden row hits this choice, it cannot hit any later choice. -/
theorem reserve_many (rows : I → List V) (i : I) (x : V) (h t : ℕ) (B : Finset I) :
    ∃ R : Finset I, ∃ S : Finset V, Disjoint R B ∧ x ∉ S ∧ R.card ≤ h*t ∧ S.card ≤ h*t ∧
      ∀ ⦃y a⦄, y ∈ rows i → Route rows x y a → a.Nodup → a.length ≤ h →
        (∀ j ∈ a, j ∉ B ∧ j ∉ R) → ∀ F : Finset I, F.card < t →
        ∃ z b, z ∈ rows i ∧ (rows i).idxOf z ≤ (rows i).idxOf y ∧
          b.Nodup ∧ b.length ≤ h ∧ (∀ j ∈ b, j ∈ R ∧ j ∉ F) ∧
          Guarded rows (fun _ v => v ∈ S) x z b := by
  classical
  induction t generalizing B with
  | zero =>
    refine ⟨∅,∅,by simp,by simp,by simp,by simp,?_⟩
    intro _ _ _ _ _ _ _ _ small
    omega
  | succ t ih =>
    let targets := (rows i).toFinset.filter fun z => ∃ a, Route rows x z a ∧
      a.Nodup ∧ a.length ≤ h ∧ ∀ j ∈ a, j ∉ B
    by_cases ex : targets.Nonempty
    · obtain ⟨z,mem,least⟩ := exists_min_image targets (rows i).idxOf ex
      obtain ⟨hit,a,path,nd,len,avoid⟩ := mem_filter.mp mem
      obtain ⟨b,T,sub,off,bound,trail⟩ := path.reserve_vertices
      obtain ⟨R,S,apart,away,size,cap,choose⟩ := ih (B ∪ a.toFinset)
      refine ⟨a.toFinset ∪ R,T ∪ S,?_,by simp [off,away],?_,?_,?_⟩
      · apply disjoint_union_left.mpr
        exact ⟨disjoint_left.mpr (fun j hj => avoid j (List.mem_toFinset.mp hj)),
          apart.mono_right subset_union_left⟩
      · rw [Nat.mul_succ,add_comm]
        exact (card_union_le ..).trans (Nat.add_le_add ((List.toFinset_card_le _).trans len) size)
      · rw [Nat.mul_succ,add_comm]
        exact (card_union_le ..).trans (Nat.add_le_add (bound.trans len) cap)
      intro y c hy back simple short alive F small
      by_cases good : ∀ j ∈ b, j ∉ F
      · have goalMem : y ∈ targets := mem_filter.mpr ⟨List.mem_toFinset.mpr hy,
          c,back,simple,short,fun j m => (alive j m).1⟩
        exact ⟨z,b,List.mem_toFinset.mp hit,least _ goalMem,nd.sublist sub,sub.length_le.trans len,
          fun j m => ⟨mem_union_left _ (List.mem_toFinset.mpr (sub.subset m)),good j m⟩,
          trail.mono (fun _ _ _ e => e) (fun _ _ e => mem_union_left _ e)⟩
      push Not at good
      obtain ⟨j,m,hj⟩ := good
      have smaller : (F.erase j).card < t := by rw [card_erase_of_mem hj]; have := card_pos.mpr ⟨j,hj⟩; omega
      have live : ∀ k ∈ c, k ∉ B ∪ a.toFinset ∧ k ∉ R := by
        intro k hk
        obtain ⟨one,two⟩ := alive k hk
        simp only [mem_union,not_or] at two ⊢
        exact ⟨⟨one,two.1⟩,two.2⟩
      obtain ⟨u,d,hu,le,one,two,ok,r⟩ := choose hy back simple short live (F.erase j) smaller
      refine ⟨u,d,hu,le,one,two,?_,r.mono (fun _ _ _ e => e) (fun _ _ e => mem_union_right _ e)⟩
      intro k hk
      have use := ok k hk
      have diff : k ≠ j := by
        rintro rfl
        exact disjoint_left.mp apart use.1 (mem_union_right _ (List.mem_toFinset.mpr (sub.subset m)))
      exact ⟨mem_union_right _ use.1,fun e => use.2 (mem_erase.mpr ⟨diff,e⟩)⟩
    refine ⟨∅,∅,by simp,by simp,by simp,by simp,?_⟩
    intro y c hy back simple short alive
    exact (ex ⟨y,mem_filter.mpr ⟨List.mem_toFinset.mpr hy,c,back,simple,short,
      fun j m => (alive j m).1⟩⟩).elim

end OnlineReachabilityPreservers.Detour
