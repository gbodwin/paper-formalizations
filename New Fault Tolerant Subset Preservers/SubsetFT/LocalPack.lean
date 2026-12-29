import SubsetFT.Zone
namespace SubsetFT.Sharp
open Directed Rect
variable {n : Nat} {I C : Type} [DecidableEq C]

/-- Remove a group through a busy hub, or pay the remaining path incidences.
The relation to be serviced need not have a unique shortest path. -/
theorem localPack (fee : I → Nat) (E : List I) (V : I → List C) (J : List C)
    (F : I → Edges n → Prop) (D : Nat) (pd : 0 < D)
    (good : ∀ i, i ∈ E → (V i).Nodup ∧ V i ⊆ J ∧
      ∃ U : Edges n, U.length ≤ (V i).length ∧ F i U)
    (hub : ∀ c, c ∈ J → ∃ U : Edges n, ∀ i, i ∈ E → c ∈ V i → U.length ≤ 2*fee i ∧ F i U) :
    ∃ B : Edges n, B.length * D ≤ J.length * D * D + 2*(E.map fee).sum ∧
      ∀ i, i ∈ E → ∃ U, U ⊆ B ∧ F i U := by
  classical
  suffices ∀ m, ∀ L : List I, L.length = m → L ⊆ E →
      ∃ B : Edges n, B.length * D ≤ J.length * D * D + 2*(L.map fee).sum ∧
        ∀ i, i ∈ L → ∃ U, U ⊆ B ∧ F i U from this _ E rfl (fun _ h => h)
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro L len sub
    by_cases busy : ∃ c, c ∈ J ∧ D ≤ loads L V c
    · obtain ⟨c,hc,le⟩ := busy
      obtain ⟨U,hu⟩ := hub c hc
      let M := L.filter fun i => !decide (c ∈ V i)
      have eq : loads L V c + M.length = L.length := by
        have h := (List.filter_append_perm (fun i => decide (c ∈ V i)) L).length_eq
        rw [List.length_append] at h
        exact h
      obtain ⟨B,k,h⟩ := ih M.length (by omega) M rfl
        (fun _ w => sub (List.mem_filter.mp w).1)
      refine ⟨U ++ B,?_,?_⟩
      · have pay : U.length * loads L V c + 2*(M.map fee).sum ≤ 2*(L.map fee).sum := by
          unfold M loads
          clear eq le M k h len ih
          induction L with
          | nil => simp
          | cons i L ih =>
            have k := ih (fun _ w => sub (List.mem_cons_of_mem _ w))
            by_cases m : c ∈ V i
            · have a := (hu i (sub List.mem_cons_self) m).1
              simp only [List.filter_cons,decide_eq_true m,ite_true,Bool.not_true,
                Bool.false_eq_true,ite_false,List.length_cons,List.map_cons,List.sum_cons,
                Nat.mul_succ,Nat.mul_add]
              omega
            · simp only [List.filter_cons,decide_eq_false m,ite_true,Bool.not_false,
                Bool.false_eq_true,ite_false,List.map_cons,List.sum_cons,Nat.mul_add]
              omega
        have := Nat.mul_le_mul_left U.length le
        rw [List.length_append,Nat.add_mul]
        omega
      intro i hi
      by_cases x : c ∈ V i
      · exact ⟨U,fun _ h => List.mem_append_left _ h,(hu i (sub hi) x).2⟩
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

theorem shortPairs {L D : Nat} {X : Hit.V n} (G : Rel n) (d : Fin n → Nat)
    (r : Fin n → Request n) (pd : 0 < D) (nd : X.Nodup)
    (inj : ∀ i, i ∈ X → ∀ j, j ∈ X → d i = d j → i = j)
    (jobs : ∀ x, x ∈ X → (r x).sound G d x ∧ (r x).len ≤ L) :
    ∃ B : Edges n, B.length*D ≤ n*D*D + 2*(n*(2*(3*(L+1))+1)) ∧
      ∀ x, x ∈ X → (r x).stored G B := by
  classical
  let fee := fun x => (zone d (3*(L+1)) x).length
  let F := fun i => (r i).stored G
  have pick : ∀ i, ∃ V : Hit.V n, i ∈ X → V.Nodup ∧
      (∀ z, z ∈ V → Through G (unit n) (r i).u (r i).v (r i).len z) ∧
      ∃ B : Edges n, B.length ≤ V.length ∧ F i B := by
    intro i
    by_cases h : i ∈ X
    · obtain ⟨V,k⟩ := recordPath (positive G) (jobs i h).1.2.1
      exact ⟨V,fun _ => k⟩
    exact ⟨[],fun k => False.elim (h k)⟩
  let V := fun i => Classical.choose (pick i)
  have use : ∀ z, z ∈ List.finRange n → ∃ U : Edges n, ∀ i, i ∈ X → z ∈ V i →
      U.length ≤ 2*fee i ∧ F i U := by
    intro z _
    let W := zone d (2*(L+1)) z
    obtain ⟨U,lim,base⟩ := localTrees G z W
    refine ⟨U,?_⟩
    intro i hi hit
    obtain ⟨⟨_,k,locality⟩,sl⟩ := jobs i hi
    have th := (Classical.choose_spec (pick i) hi).2.1 z hit
    have center := locality z th
    unfold near at center
    constructor
    · apply Nat.le_trans lim
      apply Nat.mul_le_mul_left
      apply (zone_nd (x := z) (L := 2*(L+1)) (d := d)).length_le_of_subset
      intro y hy
      have h := zone_mem.mp hy
      apply zone_mem.mpr
      unfold near at *
      omega
    · apply viaZone base k _ th
      intro y through
      have a := locality y through
      apply zone_mem.mpr
      unfold near at *
      omega
  obtain ⟨B,len,cov⟩ := localPack fee X V (List.finRange n) F D pd
    (fun i hi => let h := Classical.choose_spec (pick i) hi
                 ⟨h.1,fun _ _ => List.mem_finRange _,h.2.2⟩) use
  rw [List.length_finRange] at len
  refine ⟨B,Nat.le_trans len (Nat.add_le_add_left
    (Nat.mul_le_mul_left 2 (charge nd _ inj)) _),?_⟩
  intro i hi
  obtain ⟨A,sub,h⟩ := cov i hi
  exact h.mono (fun _ _ e => ⟨e.1,sub e.2⟩)
end SubsetFT.Sharp
