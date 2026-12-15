import OnlineReachabilityPreservers.ZoneIrisRim

/-! Reserve up to seven paths and one vertex per occurrence. The two successive cuts preserve a fixed fraction of the input. -/

set_option autoImplicit false
namespace OnlineReachabilityPreservers.EightRanks
open Finset Detour
open SevenRanks (Base Test Last score score_ge Saved apart)
local notation "Before" => SourceAudit.BeforeIn
variable {n p : ℕ} {rows kept : Fin p → List (Fin n)}
  {P A B C D E R S : Fin p} {x y z u v w t : Fin n}
private theorem pick (rows : Fin p → List (Fin n)) (F : Test n p) (d : ℕ)
    (size : ∀ ⦃i x y l⦄, F i x y l → i ∉ l ∧ l.length ≤ d) (i : Fin p) (x : Fin n) :
    ∃ b : List (Fin p), i ∉ b ∧ b.length ≤ d ∧
      ∀ y l, F i x y l → ∃ z, (rows i).idxOf y ≤ (rows i).idxOf z ∧ F i x z b := by
  classical
  let s := univ.filter (fun y => ∃ l, F i x y l)
  by_cases hs : s.Nonempty
  · obtain ⟨z,hz,top⟩ := exists_max_image s (rows i).idxOf hs
    obtain ⟨b,hb⟩ := (mem_filter.mp hz).2
    exact ⟨b,(size hb).1,(size hb).2,fun y l h =>
      ⟨z,top y (mem_filter.mpr ⟨mem_univ _,l,h⟩),hb⟩⟩
  exact ⟨[],by simp,by simp,fun y l h =>
    (hs ⟨y,mem_filter.mpr ⟨mem_univ _,l,h⟩⟩).elim⟩

private theorem chooseArc (rows : Fin p → List (Fin n)) (i : Fin p) (x : Fin n) :
    ∃ (b : List (Fin p)) (s : Finset (Fin n)), i ∉ b ∧ b.length ≤ 3 ∧
    x ∉ s ∧ s.card ≤ 1 ∧ ∀ y l, Arc rows i x y l →
      ∃ z w, (rows i).idxOf y ≤ (rows i).idxOf z ∧ Before rows i z x ∧ Rim rows i x z b w ∧ w ∈ s := by
  classical
  let u := univ.filter (fun y => ∃ l, Arc rows i x y l)
  by_cases hs : u.Nonempty
  · obtain ⟨z,hz,top⟩ := exists_max_image u (rows i).idxOf hs
    obtain ⟨b,before,w,rim⟩ := (mem_filter.mp hz).2
    have copy := rim
    obtain ⟨ne,_,_,_,_,_,_,_,_,_,_,off,len⟩ := rim
    exact ⟨b,{w},off,len,by simp [ne.symm],by simp,fun y l h =>
      ⟨z,w,top y (mem_filter.mpr ⟨mem_univ _,l,h⟩),before,copy,mem_singleton_self _⟩⟩
  exact ⟨[],∅,by simp,by simp,by simp,by simp,fun y l h =>
    (hs ⟨y,mem_filter.mpr ⟨mem_univ _,l,h⟩⟩).elim⟩

theorem reserve (rows : Fin p → List (Fin n)) (ss : ∀ i, (rows i).Nodup) :
    ∃ kept : Fin p → List (Fin n), (∀ i, (kept i).Sublist (rows i)) ∧
      (∑ i, (rows i).length) ≤ 112 * ∑ i, (kept i).length ∧
      Protected rows kept ∧ Saved rows kept (Early rows) := by
  have sizeB : ∀ ⦃i x y l⦄, Early rows i x y l → i ∉ l ∧ l.length ≤ 4 :=
    fun _ _ _ _ e => e.2.2.2
  choose a s ao al so sl aa using chooseArc rows
  choose b bo bl bb using pick rows _ _ sizeB
  let bad (v : Fin p × Fin n) := (a v.1 v.2 ++ b v.1 v.2).toFinset
  obtain ⟨mid,sub,pay,off⟩ := cut_incidence Prod.fst ss (by decide : 0 < 7) bad
    (fun ⟨i,x⟩ => by simp [bad,ao,bo])
    (fun ⟨i,x⟩ => (List.toFinset_card_le (a i x ++ b i x)).trans
      (by simp only [List.length_append];exact Nat.add_le_add (al i x) (bl i x)))
  obtain ⟨out,inside,cost,clear⟩ := cut_incidence Prod.snd (fun j => (sub j).nodup (ss j))
    (by decide : 0 < 1) (fun v => s v.1 v.2) (fun v => so _ _) (fun v => sl _ _)
  have dead (i x) (hx : x ∈ out i) j (hj : j ∈ a i x ++ b i x) : out j = [] :=
    List.eq_nil_iff_forall_not_mem.mpr fun u hu =>
      off i x ((inside i).subset hx) j u ((inside j).subset hu) (List.mem_toFinset.mpr hj)
  refine ⟨out,fun j => (inside j).trans (sub j),?_,?_,?_⟩
  · omega
  · intro i x y l hx h
    obtain ⟨z,w,le,step,rim,hw⟩ := aa i x y l h
    exact ⟨z,_,w,le,step,rim,fun j hj => dead i x hx j (List.mem_append.mpr (.inl hj)),
      fun j on => clear i x hx j w on hw⟩
  intro i x y l hx h
  obtain ⟨z,le,ok⟩ := bb i x y l h
  exact ⟨z,_,le,ok,fun j hj => dead i x hx j (List.mem_append.mpr (.inr hj))⟩

end OnlineReachabilityPreservers.EightRanks
