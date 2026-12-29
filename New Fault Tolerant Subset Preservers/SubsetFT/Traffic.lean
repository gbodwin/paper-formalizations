import SubsetFT.DistanceReview
namespace SubsetFT.Directed
variable {n : Nat} {I C : Type} [DecidableEq C]

open Classical in
noncomputable def loads (E : List I) (V : I → List C) (c : C) :=
  (E.filter fun i => decide (c ∈ V i)).length

theorem traffic (E : List I) (V : I → List C) (J : List C)
    (good : ∀ i, i ∈ E → (V i).Nodup ∧ V i ⊆ J) :
    (E.map fun i => (V i).length).sum ≤ (J.map (loads E V)).sum := by
  classical
  induction E with
  | nil => simp
  | cons i E ih =>
    obtain ⟨nd,sub⟩ := good i List.mem_cons_self
    have rec' := ih (fun j hj => good j (List.mem_cons_of_mem _ hj))
    have le := nd.length_le_of_subset (l₂ := J.filter fun c => decide (c ∈ V i))
      (fun c h => List.mem_filter.mpr ⟨sub h,by simpa⟩)
    have eq : (J.map (loads (i::E) V)).sum =
        (J.filter fun c => decide (c ∈ V i)).length + (J.map (loads E V)).sum := by
      clear le sub rec' ih good
      induction J with
      | nil => rfl
      | cons c J h =>
        simp only [List.map_cons,List.sum_cons,h]
        by_cases hc : c ∈ V i <;> simp [loads,hc] <;> omega
    rw [eq,List.map_cons,List.sum_cons]
    exact Nat.add_le_add le rec'

omit [DecidableEq C] in
theorem sumBound (J : List C) (f : C → Nat) (D : Nat) (h : ∀ c, c ∈ J → f c ≤ D) :
    (J.map f).sum ≤ J.length * D := by
  induction J with
  | nil => simp
  | cons c J ih =>
    have a := h c List.mem_cons_self
    have b := ih (fun _ w => h _ (List.mem_cons_of_mem _ w))
    rw [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul]
    omega

/-- Remove a group through a busy hub, or pay the remaining path incidences.
The relation to be serviced need not have a unique shortest path. -/
theorem pack (E : List I) (V : I → List C) (J : List C)
    (F : I → Edges n → Prop) (D : Nat) (pd : 0 < D)
    (good : ∀ i, i ∈ E → (V i).Nodup ∧ V i ⊆ J ∧
      ∃ U : Edges n, U.length ≤ (V i).length ∧ F i U)
    (hub : ∀ c, c ∈ J → ∃ U : Edges n, U.length ≤ 2*n ∧
      ∀ i, i ∈ E → c ∈ V i → F i U) :
    ∃ B : Edges n, B.length * D ≤ J.length * D * D + E.length * (2*n) ∧
      ∀ i, i ∈ E → ∃ U, U ⊆ B ∧ F i U := by
  classical
  suffices ∀ m, ∀ L : List I, L.length = m → L ⊆ E →
      ∃ B : Edges n, B.length * D ≤ J.length * D * D + L.length * (2*n) ∧
        ∀ i, i ∈ L → ∃ U, U ⊆ B ∧ F i U from this _ E rfl (fun _ h => h)
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro L len sub
    by_cases busy : ∃ c, c ∈ J ∧ D ≤ loads L V c
    · obtain ⟨c,hc,le⟩ := busy
      obtain ⟨U,lu,hu⟩ := hub c hc
      let M := L.filter fun i => !decide (c ∈ V i)
      have eq : loads L V c + M.length = L.length := by
        have h := (List.filter_append_perm (fun i => decide (c ∈ V i)) L).length_eq
        rw [List.length_append] at h
        exact h
      obtain ⟨B,k,h⟩ := ih M.length (by omega) M rfl
        (fun _ w => sub (List.mem_filter.mp w).1)
      refine ⟨U ++ B,?_,?_⟩
      · have b := Nat.mul_le_mul lu le
        rw [Nat.mul_comm (2*n)] at b
        have a := congrArg (· * (2*n)) eq
        rw [Nat.add_mul] at a
        rw [List.length_append,Nat.add_mul]
        omega
      intro i hi
      by_cases x : c ∈ V i
      · exact ⟨U,fun _ h => List.mem_append_left _ h,hu i (sub hi) x⟩
      obtain ⟨R,g,r⟩ := h i (List.mem_filter.mpr ⟨hi,by simp [x]⟩)
      exact ⟨R,fun _ w => List.mem_append_right _ (g w),r⟩
    · have small := sumBound J (loads L V) D (fun c hc =>
        Nat.le_of_not_gt fun lt => busy ⟨c,hc,Nat.le_of_lt lt⟩)
      have bound := Nat.le_trans (traffic L V J (fun i hi =>
        let a := good i (sub hi); ⟨a.1,a.2.1⟩)) small
      suffices ∃ B : Edges n, B.length ≤ (L.map fun i => (V i).length).sum ∧
          ∀ i, i ∈ L → ∃ U, U ⊆ B ∧ F i U by
        obtain ⟨B,h,k⟩ := this
        exact ⟨B,Nat.le_trans (Nat.mul_le_mul_right D (Nat.le_trans h bound))
          (Nat.le_add_right _ _),k⟩
      clear bound small busy len ih
      induction L with
      | nil => exact ⟨[],by simp,by simp⟩
      | cons i L ih =>
        obtain ⟨U,h,k⟩ := (good i (sub List.mem_cons_self)).2.2
        obtain ⟨B,l,r⟩ := ih (fun _ h => sub (List.mem_cons_of_mem _ h))
        refine ⟨U ++ B,by rw [List.length_append,List.map_cons,List.sum_cons];omega,?_⟩
        intro j hj
        rcases List.mem_cons.mp hj with rfl|a
        · exact ⟨U,fun _ w => List.mem_append_left _ w,k⟩
        obtain ⟨R,g,t⟩ := r j a
        exact ⟨R,fun _ w => List.mem_append_right _ (g w),t⟩
end SubsetFT.Directed
