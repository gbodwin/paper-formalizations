import OnlineReachabilityPreservers.InclineKeys

/-! A return in its own position block requires separate treatment.
The capacity of each such block pays for reversing the functional dependence. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Incline
open Finset
variable {n p L : ℕ} {u : Fin p → List (Fin n)} {i : Fin p} {S : Finset (Fin n)}

theorem near (nd : (u i).Nodup) (pos : 0 < L) (sub : S ⊆ mixed u i L)
    (same : ∀ x ∈ S, loc u i L x = b u i L x) (good : Independent (rise u i L) S) :
    ∃ T ⊆ S, S.card^2 ≤ ((u i).length+L)*T.card ∧ Independent (fall u i L) T := by
  have force (x) (mx : x ∈ S) (y) (my : y ∈ S) (eq : a u i L x = a u i L y) :
      b u i L x ≤ b u i L y := by
    by_contra! lt
    have before : (u i).idxOf y < (u i).idxOf x := by
      rw [← same y my,← same x mx] at lt
      exact lt_of_not_ge fun le => lt.not_ge (Nat.div_le_div_right le)
    exact good y my x mx ⟨before,eq.symm,lt⟩
  have width (j) : (S.filter fun x => b u i L x = j).card ≤ L := by
    have part : (S.filter fun x => b u i L x = j) ⊆ (localPathBlock (u i) L j.val).toFinset := by
      intro x m
      obtain ⟨mx,eq⟩ := mem_filter.mp m
      exact List.mem_toFinset.mpr (mem_localPathBlock.mpr
        ⟨List.mem_toFinset.mp (mem_sdiff.mp (sub mx)).1,congrArg Fin.val ((same x mx).trans eq)⟩)
    exact (card_le_card part).trans ((List.toFinset_card_le _).trans (localPathBlock_length _ nd pos _))
  obtain ⟨T,part,pay,predict⟩ := reverseKey S (a u i L) (b u i L)
    (fun x mx y my eq => le_antisymm (force x mx y my eq) (force y my x mx eq.symm)) width
  refine ⟨T,part,pay.trans (Nat.mul_le_mul_right _ ?_),fun x mx y my h =>
    h.2.2.ne (predict y my x mx h.2.1.symm)⟩
  simp only [Key,Fintype.card_fin,add_mul,one_mul]
  exact Nat.add_le_add_right (Nat.div_mul_le_self ..) _

theorem byArc (good : Independent (rise u i L) S)
    (far : ∀ x ∈ S, ∀ y ∈ S, loc u i L x ≠ b u i L y) :
    Safe u i L S (a u i L) := by
  intro z mz w mw before eq x mx h
  rcases h with ⟨lo,hi⟩|⟨lo,hi⟩
  · exact le_antisymm hi (eq.trans_le lo)
  have le : b u i L w ≤ b u i L z :=
    le_of_not_gt fun lt => good z mz w mw ⟨before,eq,lt⟩
  exact (far x mx z mz (le_antisymm (hi.trans le) lo)).elim

theorem chooseKey (nd : (u i).Nodup) (pos : 0 < L) (sub : S ⊆ mixed u i L)
    (skip : ∀ x ∈ mixed u i L, loc u i L x ≠ a u i L x)
    (good : Independent (fall u i L) S ∨ Independent (rise u i L) S) :
    ∃ T ⊆ S, ∃ key, S.card^2 ≤ 125*((u i).length+L)*T.card ∧ Safe u i L T key := by
  have small : S.card ≤ (u i).length+L := (card_le_card
    (sub.trans (show mixed u i L ⊆ (u i).toFinset from sdiff_subset))).trans
      ((List.toFinset_card_le _).trans (Nat.le_add_right ..))
  have easy (T : Finset (Fin n)) (pay : S.card ≤ 5*T.card) :
      S.card^2 ≤ 125*((u i).length+L)*T.card := by
    rw [pow_two]
    exact (Nat.mul_le_mul small pay).trans (by nlinarith)
  rcases good with first|second
  · obtain ⟨T,part,pay,ok⟩ := byReturn sub skip first
    exact ⟨T,part,_,easy T pay,ok⟩
  obtain ⟨U,part,pay,caseU⟩ := exists_fifth_equal_or_cut S (loc u i L) (b u i L)
  have indep : Independent (rise u i L) U := fun x mx y my => second x (part mx) y (part my)
  rcases caseU with same|far
  · obtain ⟨A,inside,gain,first⟩ := near nd pos (part.trans sub) same indep
    obtain ⟨T,keep,size,ok⟩ := byReturn (inside.trans (part.trans sub)) skip first
    refine ⟨T,keep.trans (inside.trans part),_,?_,ok⟩
    calc
      _ ≤ (5*U.card)^2 := Nat.pow_le_pow_left pay _
      _ = 25*U.card^2 := by ring
      _ ≤ 25*(((u i).length+L)*(5*T.card)) :=
        Nat.mul_le_mul_left _ (gain.trans (Nat.mul_le_mul_left _ size))
      _ = _ := by ring
  exact ⟨U,part,_,easy U pay,byArc indep far⟩

end OnlineReachabilityPreservers.Incline
