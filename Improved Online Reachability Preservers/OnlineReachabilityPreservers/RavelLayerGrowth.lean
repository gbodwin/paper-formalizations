import OnlineReachabilityPreservers.RavelLayers

/-! Each surviving occurrence needs distinct earlier closing rows
and a long initial segment in the preceding round. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Ravel
open Finset
variable {n p D r : ℕ} {rows : Fin p → List (Fin n)} {i : Fin p} {x : Fin n}

theorem witnesses (hit : x ∈ strip rows D i) :
    ∃ s, Matching rows (total rows / p) i x s ∧ D < s.card := by
  classical
  have h := of_decide_eq_true (List.mem_filter.mp hit).2
  by_contra! bad
  exact (not_le.mpr h) (width_le bad)

theorem initial (hit : x ∈ strip rows D i) :
    D*(total rows / p) + 3 ≤ (rows i).idxOf x := by
  obtain ⟨s,m,rich⟩ := witnesses hit
  let L := total rows / p
  have found : ∃ a ∈ s, D ≤ destination rows L i a := by
    by_contra! no
    have sub : s.image (destination rows L i) ⊆ range D := by
      intro j hj
      obtain ⟨a,ha,rfl⟩ := mem_image.mp hj
      exact mem_range.mpr (no a ha)
    have le := card_le_card sub
    rw [card_range,card_image_of_injOn m.right] at le
    omega
  obtain ⟨a,ha,large⟩ := found
  have le : D*L ≤ (rows i).idxOf a.2 :=
    (Nat.mul_le_mul_right L large).trans (Nat.div_mul_le_self _ _)
  obtain ⟨_,_,_,_,_,yw,xw,yt⟩ := m.via a ha
  have one := yt.1.2.2
  have two := yw.2.2
  have three := xw.1.2.2
  change D*L + 3 ≤ _
  omega

theorem earlier
    (unique : ∀ ⦃a b u v⦄, a ≠ b → u ∈ rows a → u ∈ rows b → v ∈ rows a → v ∈ rows b → u = v)
    (hit : x ∈ strip rows D i) :
    ∃ S : Finset (Fin p), D < S.card ∧ ∀ j ∈ S, j < i ∧ rows j ≠ [] := by
  classical
  obtain ⟨s,m,rich⟩ := witnesses hit
  have closes (a) (h : a ∈ s) :
      ∃ j, j < i ∧ a.2 ∈ rows j ∧ a.2 ∈ rows i := by
    obtain ⟨_,_,_,_,_,_,_,start⟩ := m.via a h
    obtain ⟨before,_,j,_,_,_,_,last,lt⟩ := start
    exact ⟨j,lt,last.2.1,before.1⟩
  have : Nonempty (Fin p) := ⟨i⟩
  choose! f spec using closes
  have inj : Set.InjOn f ↑s := by
    intro a ha b hb e
    obtain ⟨lt,ha',on⟩ := spec a ha
    have hb' := (spec b hb).2.1
    rw [← e] at hb'
    have same := unique lt.ne ha' on hb' (spec b hb).2.2
    apply m.right ha hb
    simp only [destination,same]
  refine ⟨s.image f,by rwa [card_image_of_injOn inj],?_⟩
  intro j hj
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hj
  exact ⟨(spec a ha).1,List.ne_nil_of_mem (spec a ha).2.1⟩

theorem arrival
    (unique : ∀ ⦃a b u v⦄, a ≠ b → u ∈ rows a → u ∈ rows b → v ∈ rows a → v ∈ rows b → u = v)
    (hit : x ∈ layer rows D r i) : r*(D+1) ≤ i.val := by
  induction r generalizing i x with
  | zero => simp
  | succ t ih =>
    have sub := layer_sub rows D t
    obtain ⟨S,rich,closes⟩ := earlier (rows := layer rows D t)
      (fun {a b _ _} ne u v w z => unique ne ((sub a).subset u) ((sub b).subset v)
        ((sub a).subset w) ((sub b).subset z)) hit
    have into : (S : Set (Fin p)).MapsTo (fun j => j.val) ↑(Finset.Ico (t*(D+1)) i.val) := by
      intro j hj
      obtain ⟨lt,ne⟩ := closes j hj
      obtain ⟨y,hy⟩ := List.exists_mem_of_ne_nil _ ne
      exact mem_Ico.mpr ⟨ih hy,lt⟩
    have le := card_le_card_of_injOn (fun j : Fin p => j.val) into Fin.val_injective.injOn
    rw [Nat.card_Ico] at le
    rw [Nat.succ_mul]
    omega

end OnlineReachabilityPreservers.Ravel
