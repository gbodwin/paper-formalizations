import OnlineReachabilityPreservers.HalfSixTerminalScore

/-! Endpoint order restrictions on two triangles using a common row. -/

set_option autoImplicit false

namespace OnlineReachabilityPreservers
local notation "Before" => SourceAudit.BeforeIn
variable {I V : Type*} [LinearOrder I] [DecidableEq V] {rows : I → List V}

private theorem no_early_four_step {a b c d r : I} {v w x y z : V}
    (free : HalfBridgeFree (Before rows) 5)
    (e : Before rows a v w) (f : Before rows b w x)
    (g : Before rows c x y) (h : Before rows d y z)
    (shortcut : Before rows r v z) (early : d < r)
    (vx : v ≠ x) (vy : v ≠ y) (wy : w ≠ y) (wz : w ≠ z) (xz : x ≠ z)
    (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d) (bc : b ≠ c) (bd : b ≠ d) (cd : c ≠ d)
    (ra : r ≠ a) (rb : r ≠ b) (rc : r ≠ c) : False := by
  let bad : Bridge (Before rows) 3 := by
    refine ⟨![v,w,x,y,z],![a,b,c,d],r,?_,?_,?_,shortcut,?_⟩
    · have vw := listBefore_ne e
      have wx := listBefore_ne f
      have xy := listBefore_ne g
      have yz := listBefore_ne h
      have vz := listBefore_ne shortcut
      intro i j eq
      fin_cases i <;> fin_cases j <;> simp at eq ⊢ <;> first | contradiction | (symm at eq; contradiction)
    · intro i j eq
      fin_cases i <;> fin_cases j <;> simp at eq ⊢ <;> first | contradiction | (symm at eq; contradiction)
    · intro i
      fin_cases i
      exacts [ra,rb,rc,early.ne']
    · intro i
      fin_cases i
      exacts [e,f,g,h]
  exact free (by decide) bad early

private theorem no_early_three_step {a b c r : I} {v w x y : V}
    (free : HalfBridgeFree (Before rows) 5)
    (e : Before rows a v w) (f : Before rows b w x) (g : Before rows c x y)
    (shortcut : Before rows r v y) (early : c < r)
    (vx : v ≠ x) (wy : w ≠ y) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (ra : r ≠ a) (rb : r ≠ b) : False := by
  let bad : Bridge (Before rows) 2 := by
    refine ⟨![v,w,x,y],![a,b,c],r,?_,?_,?_,shortcut,?_⟩
    · have vw := listBefore_ne e
      have wx := listBefore_ne f
      have xy := listBefore_ne g
      have vy := listBefore_ne shortcut
      intro i j eq
      fin_cases i <;> fin_cases j <;> simp at eq ⊢ <;> first | contradiction | (symm at eq; contradiction)
    · intro i j eq
      fin_cases i <;> fin_cases j <;> simp at eq ⊢ <;> first | contradiction | (symm at eq; contradiction)
    · intro i
      fin_cases i
      exacts [ra,rb,early.ne']
    · intro i
      fin_cases i
      exacts [e,f,g]
  exact free (by decide) bad early

section
variable (free : HalfBridgeFree (Before rows) 5)
    (unique : ∀ {i j x y}, i ≠ j → x ∈ rows i → x ∈ rows j → y ∈ rows i → y ∈ rows j → x = y)
    {P B C R S : I} {x y z u t : V}

include free unique

/-- A return ending before the first arc begins must leave on the same row as the second arc. -/
theorem halfSix_first_arc_shared_return
    (xy : Before rows P x y) (yz : Before rows P y z)
    (pb : P ≠ B) (pc : P ≠ C) (pr : P ≠ R) (ps : P ≠ S)
    (zu : Before rows B z u) (ux : Before rows C u x)
    (yt : Before rows R y t) (zt : Before rows S z t)
    (early : R < S) : B = S := by
  have xz : Before rows P x z := ⟨xy.1,yz.2.1,xy.2.2.trans yz.2.2⟩
  have nxy := listBefore_ne xy
  have nxz := listBefore_ne xz
  have nyz := listBefore_ne yz
  have BC : B ≠ C := fun eq => nxz.symm (unique pb yz.2.1 zu.1 xy.1 (eq.symm ▸ ux.2.1))
  have BR : B ≠ R := fun eq => nyz.symm (unique pb yz.2.1 zu.1 xy.2.1 (eq.symm ▸ yt.1))
  have CR : C ≠ R := fun eq => nxy (unique pc xy.1 ux.2.1 xy.2.1 (eq.symm ▸ yt.1))
  have CS : C ≠ S := fun eq => nxz (unique pc xy.1 ux.2.1 yz.2.1 (eq.symm ▸ zt.1))
  by_contra BS
  change B ≠ S at BS
  have nut : u ≠ t := fun eq => listBefore_ne zu (unique BS zu.1 zt.1 zu.2.1 (eq.symm ▸ zt.2.1))
  have nyu : y ≠ u := by
    intro eq
    exact listBefore_ne zu (unique pb xy.2.1 (eq.symm ▸ zu.2.1) yz.2.1 zu.1 |>.symm.trans eq)
  have nxt : x ≠ t := by
    intro eq
    exact (listBefore_ne zt).symm (Eq.symm (unique ps xy.1 (eq.symm ▸ zt.2.1) yz.2.1 zt.1 |>.symm.trans eq))
  exact no_early_four_step free zu ux xy yt zt early
    nxz.symm nyz.symm nyu.symm nut nxt
    BC pb.symm BR pc.symm CR pr BS.symm CS.symm ps.symm

/-- A second arc cannot have a return from its endpoint to before its start when the first arc arrives later. -/
theorem halfSix_second_arc_no_shared_return
    (xy : Before rows P x y) (yz : Before rows P y z)
    (pb : P ≠ B) (pc : P ≠ C) (pr : P ≠ R) (ps : P ≠ S)
    (zu : Before rows B z u) (ux : Before rows C u x)
    (ty : Before rows R t y) (tz : Before rows S t z)
    (early : P < R) : False := by
  have xz : Before rows P x z := ⟨xy.1,yz.2.1,xy.2.2.trans yz.2.2⟩
  have nxy := listBefore_ne xy
  have nxz := listBefore_ne xz
  have nyz := listBefore_ne yz
  have BC : B ≠ C := fun eq => nxz.symm (unique pb yz.2.1 zu.1 xy.1 (eq.symm ▸ ux.2.1))
  have BR : B ≠ R := fun eq => nyz.symm (unique pb yz.2.1 zu.1 xy.2.1 (eq.symm ▸ ty.2.1))
  have CR : C ≠ R := fun eq => nxy (unique pc xy.1 ux.2.1 xy.2.1 (eq.symm ▸ ty.2.1))
  have CS : C ≠ S := fun eq => nxz (unique pc xy.1 ux.2.1 yz.2.1 (eq.symm ▸ tz.2.1))
  have RS : R ≠ S := fun eq => nyz (unique pr xy.2.1 ty.2.1 yz.2.1 (eq.symm ▸ tz.2.1))
  have nut : u ≠ t := by
    intro eq
    have same : B = S := by
      by_contra diff
      exact listBefore_ne zu (unique diff zu.1 tz.2.1 zu.2.1 (eq.symm ▸ tz.1))
    subst S
    subst t
    exact zu.2.2.asymm tz.2.2
  have nyu : y ≠ u := by
    intro eq
    exact listBefore_ne zu (unique pb xy.2.1 (eq.symm ▸ zu.2.1) yz.2.1 zu.1 |>.symm.trans eq)
  have nxt : x ≠ t := by
    intro eq
    exact listBefore_ne tz (Eq.symm (unique ps xy.1 (eq.symm ▸ tz.1) yz.2.1 tz.2.1 |>.symm.trans eq))
  have BS : B ≠ S := by
    intro eq
    subst S
    have tu : Before rows B t u := ⟨tz.1,zu.2.1,tz.2.2.trans zu.2.2⟩
    exact no_early_three_step free tu ux xy ty early nxt.symm nyu.symm BC pb.symm pc.symm BR.symm CR.symm
  exact no_early_four_step free tz zu ux xy ty early
    nut.symm nxt.symm nxz.symm nyz.symm nyu.symm
    BS.symm CS.symm ps.symm BC pb.symm pc.symm RS BR.symm CR.symm

/-- An earlier closing return from the river endpoint cannot land strictly inside the river. -/
theorem halfSix_river_no_inner_return
    (xy : Before rows P x y) (yz : Before rows P y z)
    (pb : P ≠ B) (pc : P ≠ C) (pr : P ≠ R) (ps : P ≠ S)
    (zu : Before rows B z u) (uy : Before rows C u y)
    (xt : Before rows R x t) (tz : Before rows S t z)
    (early : C < P) : False := by
  have xz : Before rows P x z := ⟨xy.1,yz.2.1,xy.2.2.trans yz.2.2⟩
  have nxy := listBefore_ne xy
  have nxz := listBefore_ne xz
  have nyz := listBefore_ne yz
  have BC : B ≠ C := fun eq => nyz.symm (unique pb yz.2.1 zu.1 xy.2.1 (eq.symm ▸ uy.2.1))
  have BR : B ≠ R := fun eq => nxz.symm (unique pb yz.2.1 zu.1 xy.1 (eq.symm ▸ xt.1))
  have CR : C ≠ R := fun eq => nxy.symm (unique pc xy.2.1 uy.2.1 xy.1 (eq.symm ▸ xt.1))
  have CS : C ≠ S := fun eq => nyz (unique pc xy.2.1 uy.2.1 yz.2.1 (eq.symm ▸ tz.2.1))
  have RS : R ≠ S := fun eq => nxz (unique pr xy.1 xt.1 yz.2.1 (eq.symm ▸ tz.2.1))
  have nut : u ≠ t := by
    intro eq
    have same : B = S := by
      by_contra diff
      exact listBefore_ne zu (unique diff zu.1 tz.2.1 zu.2.1 (eq.symm ▸ tz.1))
    subst S
    subst t
    exact zu.2.2.asymm tz.2.2
  have nxu : x ≠ u := by
    intro eq
    exact listBefore_ne zu (unique pb xy.1 (eq.symm ▸ zu.2.1) yz.2.1 zu.1 |>.symm.trans eq)
  have nyt : y ≠ t := by
    intro eq
    exact listBefore_ne tz (Eq.symm (unique ps xy.2.1 (eq.symm ▸ tz.1) yz.2.1 tz.2.1 |>.symm.trans eq))
  have BS : B ≠ S := by
    intro eq
    subst S
    have tu : Before rows B t u := ⟨tz.1,zu.2.1,tz.2.2.trans zu.2.2⟩
    exact no_early_three_step free xt tu uy xy early nxu nyt.symm BR.symm CR.symm BC pr pb
  exact no_early_four_step free xt tz zu uy xy early
    nxz nxu nut.symm nyt.symm nyz.symm
    RS BR.symm CR.symm BS.symm CS.symm BC pr ps pb

end

/-- The return and the second arc share the row leaving z. -/
def SharedDeparture (rows : I → List V) (P : I) (z : V) (B : I) : Prop :=
  ∃ (C R : I) (x y u t : V), P ≠ B ∧ P ≠ C ∧ P ≠ R ∧
    Before rows P x y ∧ Before rows P y z ∧ Before rows B z u ∧ Before rows C u x ∧
    Before rows R y t ∧ Before rows B z t ∧ R < B

/-- At most one departure can cause an exception at a given incidence. -/
theorem sharedDeparture_unique (free : HalfBridgeFree (Before rows) 5)
    (unique : ∀ {i j x y}, i ≠ j → x ∈ rows i → x ∈ rows j → y ∈ rows i → y ∈ rows j → x = y)
    {P B S : I} {z : V} (first : SharedDeparture rows P z B)
    (second : SharedDeparture rows P z S) : B = S := by
  obtain ⟨C,R,x,y,u,t,pb,pc,pr,xy,yz,zu,ux,yt,zt,early⟩ := first
  obtain ⟨C',R',x',y',u',t',ps,pc',pr',xy',yz',zu',ux',yt',zt',early'⟩ := second
  rcases le_total ((rows P).idxOf y) ((rows P).idxOf y') with h | h
  · exact halfSix_first_arc_shared_return free (fun {_ _ _ _} => unique)
      ⟨xy.1,yz'.1,xy.2.2.trans_le h⟩ yz' pb pc pr' ps zu ux yt' zt' early'
  · exact (halfSix_first_arc_shared_return free (fun {_ _ _ _} => unique)
      ⟨xy'.1,yz.1,xy'.2.2.trans_le h⟩ yz ps pc' pr pb zu' ux' yt zt early).symm

open Finset

/-- A directed cut at each label prevents every exceptional shared departure
from surviving, while retaining at least one fifth at each label. -/
theorem exists_no_shared_departure [Fintype I] [Fintype V]
    (rows : I → List V) (simple : ∀ i, (rows i).Nodup)
    (free : HalfBridgeFree (Before rows) 6)
    (unique : ∀ {i j x y}, i ≠ j → x ∈ rows i → x ∈ rows j → y ∈ rows i → y ∈ rows j → x = y) :
    ∃ kept : I → List V, (∀ i, (kept i).Sublist (rows i)) ∧
      HalfBridgeFree (Before kept) 6 ∧
      (∀ z, (occurrences (fun i => (rows i).toFinset) z).card ≤
        5 * (occurrences (fun i => (kept i).toFinset) z).card) ∧
      (∑ i, (rows i).length) ≤ 5 * ∑ i, (kept i).length ∧
      (∀ P z B, ¬ SharedDeparture kept P z B) := by
  classical
  have five : HalfBridgeFree (Before rows) 5 := fun _ h => free (by omega)
  let s (z : V) := occurrences (fun i => (rows i).toFinset) z
  let nextRow (z : V) (P : I) :=
    if h : ∃ B, SharedDeparture rows P z B then h.choose else P
  have value {P z B} (h : SharedDeparture rows P z B) : nextRow z P = B := by
    have ex : ∃ B, SharedDeparture rows P z B := ⟨B,h⟩
    unfold nextRow
    rw [dite_eq_left ex]
    exact sharedDeparture_unique five (fun {_ _ _ _} => unique) ex.choose_spec h
  choose t sub large safe using fun z => exists_fifth_equal_or_cut (s z) id (nextRow z)
  let kept (i : I) := (rows i).filter fun z => decide (i ∈ t z)
  have inside (i : I) : (kept i).Sublist (rows i) := List.filter_sublist
  have step {i x y} (h : Before kept i x y) : Before rows i x y :=
    listBefore_of_sublist (simple i) (inside i) h
  have degree (z : V) : (s z).card ≤ 5 * (occurrences (fun i => (kept i).toFinset) z).card := by
    refine (large z).trans (Nat.mul_le_mul_left _ (card_le_card ?_))
    intro i hi
    have hit := sub z hi
    simp only [s,mem_occurrences,List.mem_toFinset] at hit
    simp only [kept,mem_occurrences,List.mem_toFinset,List.mem_filter,decide_eq_true_eq]
    exact ⟨hit,hi⟩
  refine ⟨kept,inside,?_,degree,?_,?_⟩
  · intro k hk b early
    exact free hk (b.mapVertices id Function.injective_id (fun _ _ _ h => step h)) early
  · have total := sum_le_sum (s := univ) fun z _ => degree z
    have nd (i) := (inside i).nodup (simple i)
    simp only [s,← mul_sum,sum_occurrences,List.toFinset_card_of_nodup (simple _),
      List.toFinset_card_of_nodup (nd _)] at total
    exact total
  · intro P z B h
    obtain ⟨C,R,x,y,u,w,pb,pc,pr,xy,yz,zu,ux,yw,zw,early⟩ := h
    have old : SharedDeparture rows P z B :=
      ⟨C,R,x,y,u,w,pb,pc,pr,step xy,step yz,step zu,step ux,step yw,step zw,early⟩
    have a : P ∈ t z := of_decide_eq_true (List.mem_filter.mp yz.2.1).2
    have b : B ∈ t z := of_decide_eq_true (List.mem_filter.mp zu.1).2
    rcases safe z with eq | ne
    · exact pb ((eq P a).trans (value old))
    · exact ne B b P a (value old).symm

/-- For arbitrary simple indexed input, first prune opposite intersections.
The two restrictions together keep a tenth including the nonempty-row credit. -/
theorem exists_half_six_row_endpoint_repair [Fintype V] {p : ℕ}
    (rows : Fin p → List V) (simple : ∀ i, (rows i).Nodup)
    (free : HalfBridgeFree (Before rows) 6) :
    ∃ kept : Fin p → List V, (∀ i, (kept i).Sublist (rows i)) ∧
      (∀ i, (kept i).Nodup) ∧ HalfBridgeFree (Before kept) 6 ∧
      (∀ ⦃i j x y⦄, i ≠ j → x ∈ kept i → x ∈ kept j → y ∈ kept i → y ∈ kept j → x = y) ∧
      (∑ i, (rows i).length) + (univ.filter fun i => rows i ≠ []).card ≤
        10 * (∑ i, (kept i).length) ∧ (∀ P z B, ¬ SharedDeparture kept P z B) := by
  have sub := removeOppositeIntersections_sublist rows
  obtain ⟨kept,inside,ok,_,mass,safe⟩ := exists_no_shared_departure
    (removeOppositeIntersections rows) (fun i => (sub i).nodup (simple i))
    (removeOppositeIntersections_halfFree simple free)
    (fun {_ _ _ _} ne => removeOppositeIntersections_unique simple free (by decide) ne)
  have credit := removeOppositeIntersections_mass_with_nonempty_paths simple free (by decide)
  have project (i) := (inside i).trans (sub i)
  exact ⟨kept,project,fun i => (project i).nodup (simple i),ok,
    fun {i j _ _} ne a b c d => removeOppositeIntersections_unique simple free (by decide) ne
      ((inside i).subset a) ((inside j).subset b) ((inside i).subset c) ((inside j).subset d),
    by omega,safe⟩

end OnlineReachabilityPreservers
