import OnlineReachabilityPreservers.TerminalSplice

/-! Propagate the order of the direct path from visit to visit.
The number of internal visits is unrestricted. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.TerminalSequence
open Detour Finset TerminalCut
local notation "Before" => SourceAudit.BeforeIn
variable {p K t t' : ℕ} {V : Type} [LinearOrder V] {rows kept : Fin p → List V}
variable {W : Type} [LinearOrder W] {copies : Fin p → List W} {d : ℕ}
  {v : Fin (d+2) → V} {r : Fin (d+1) → Fin p}

/-- From a departure at j+1 until the next arrival at i there is no
intermediate visit. Splicing permits one unit of slack at each visit. -/
theorem carry (ss : ∀ i, (rows i).Nodup) (sub : ∀ i, (kept i).Sublist (rows i))
    (nd : Function.Injective r) (step : ∀ j, Before kept (r j) (v j.castSucc) (v j.succ))
    {j i : Fin (d+1)} {w : V} {R : Fin p}
    (lt : j.val < i.val) (start : v j.succ = w) (stop : v i.succ = w)
    (gap : ∀ z : Fin (d+1), j.val < z.val → z.val < i.val → v z.succ ≠ w)
    (ready : ∀ z : Fin (d+1), z.val = j.val+1 → j.val+2 ≤ i.val →
      ∃ t S, t ≤ j.val+1 ∧ Reserved rows kept t ∧ R ≤ S ∧ Possible rows t w (r z) S) :
    ∃ S, R ≤ S ∧ Possible rows i.val w (r i) S := by
  let z : Fin (d+1) := ⟨j.val+1,by omega⟩
  have first : Before kept (r z) w (v z.succ) := by
    have a : Before kept (r z) (v j.succ) (v z.succ) := step z
    rwa [start] at a
  have room : j.val+2 ≤ i.val := by
    by_contra! short
    have eq : z = i := Fin.ext (by change j.val+1 = i.val; omega)
    exact listBefore_ne first (by rw [eq,stop])
  obtain ⟨t,S,len,cut,le,possible⟩ := ready z rfl room
  obtain ⟨b,route,clean,size,use⟩ := segment (v:=v) nd (j.val+2) i.val room (by omega)
    (G:=fun _ w' => w' ≠ w) (rows:=kept) (fun a lo hi => ⟨step a,gap a (by omega) hi⟩)
  have last : Before kept (r i) (v i.castSucc) w := by rw [← stop]; exact step i
  have simple : (r i :: r z :: b).Nodup := by
    have nz : i ≠ z := by
      intro eq
      have : i.val = j.val+1 := congrArg Fin.val eq
      omega
    refine List.nodup_cons.mpr ⟨?_,List.nodup_cons.mpr ⟨?_,clean⟩⟩
    · intro m
      rcases List.mem_cons.mp m with e|m
      · exact nz (nd e)
      obtain ⟨a,_,hi,e⟩ := use _ m
      exact hi.ne (congrArg Fin.val (nd e))
    intro m
    obtain ⟨a,lo,_,e⟩ := use _ m
    have : a.val = j.val+1 := congrArg Fin.val (nd e)
    omega
  obtain ⟨P,h,good⟩ := splice ss sub cut first route last simple
    (by omega : t+1+b.length ≤ i.val) possible
  exact ⟨P,le.trans h,good⟩

/-- It suffices to separate the entrance ranks at any collection of
lengths meeting every pair of consecutive candidate lengths. -/
theorem copies_free_spaced {g : ℕ} (gapSize : NoCycle kept g) (ss : ∀ i, (rows i).Nodup) (sub : ∀ i, (kept i).Sublist (rows i))
    (free : HalfBridgeFree (Before rows) K)
    (T : ℕ → Prop) (choose : ∀ j, 0 < j → j+g+4 ≤ K → ∃ t, T t ∧ j ≤ t ∧ t ≤ j+1)
    (cut : ∀ t, T t → Reserved rows kept t)
    (project : W → V) (steps : ∀ ⦃i x y⦄, Before copies i x y → Before kept i (project x) (project y))
    (force : ∀ ⦃R i z : Fin p⦄ ⦃x y : W⦄, x ∈ copies R → y ∈ copies i → y ∈ copies z →
      project y = project x → R ≤ i → ∀ t, T t →
      (∃ S, R ≤ S ∧ Possible rows t (project x) i S) →
      (∀ S, Possible rows t (project x) z S → S ≤ R) → x = y) :
    HalfBridgeFree (Before copies) K := by
  intro d small b early
  let v := project ∘ b.vertex
  let w := v (Fin.last (d+1))
  have lift {j x y} (xy : Before kept j x y) :=
    listBefore_of_sublist (ss j) (sub j) xy
  have step (j) : Before kept (b.arc j) (v j.castSucc) (v j.succ) := steps (b.arcStep j)
  have old (j) := lift (step j)
  have river : Before rows b.river (v 0) w := lift (steps b.riverStep)
  let rec visit (i : Fin (d+1)) (hit : v i.succ = w) :
      ∃ S, b.river ≤ S ∧ Possible rows i.val w (b.arc i) S := by
    let A := univ.filter fun j : Fin (d+1) => j.val < i.val ∧ v j.succ = w
    by_cases ne : A.Nonempty
    · let j := A.max' ne
      obtain ⟨lt,start⟩ := (mem_filter.mp (show j ∈ A from max'_mem _ _)).2
      have gap (q : Fin (d+1)) (low : j.val < q.val) (hi : q.val < i.val) (eq : v q.succ = w) :
          False := (show j < q from low).not_ge (A.le_max' q (mem_filter.mpr ⟨mem_univ _,hi,eq⟩))
      obtain ⟨S,lower,entered⟩ := visit j start
      have late := lower.trans (arrival free (by omega) entered)
      have pos : 0 < j.val := by
        by_contra! neg
        have cmp := old j
        rw [start,show j = 0 by exact Fin.ext (by change j.val = 0; omega)] at cmp
        exact no_parallel_list_steps free (by omega) (b.river_ne_arc 0) river cmp
      refine carry ss sub b.distinctArcs step lt start hit gap ?_
      intro z eq room
      have dist := spacing b.distinctArcs gapSize step lt (start.trans hit.symm)
      obtain ⟨t,one,lo,hi⟩ := choose j.val pos (by omega)
      have lower' : ∃ S, b.river ≤ S ∧ Possible rows t w (b.arc j) S := by
        obtain ⟨a,len,rest⟩ := entered
        exact ⟨S,lower,a,len.trans lo,rest⟩
      have here : b.vertex j.succ ∈ copies (b.arc z) := by
        rw [show j.succ = z.castSucc by exact Fin.ext eq.symm]
        exact (b.arcStep z).1
      by_cases good : ∀ P, Possible rows t w (b.arc z) P → P ≤ b.river
      · have e := force b.riverStep.2.1 (b.arcStep j).2.1 here start late t one lower' good
        have : d+1 = j.val+1 := congrArg Fin.val (b.distinctVertices e)
        omega
      push Not at good
      obtain ⟨P,entry,gt⟩ := good
      exact ⟨t,P,hi,cut t one,gt.le,entry⟩
    refine ⟨b.river,le_rfl,possible_of_visit b.distinctArcs old b.river_ne_arc river le_rfl hit ?_⟩
    exact fun q lt eq => ne ⟨q,mem_filter.mpr ⟨mem_univ _,lt,eq⟩⟩
  termination_by i.val
  decreasing_by exact lt
  obtain ⟨S,le,entry⟩ := visit (Fin.last d) rfl
  exact early.not_ge (le.trans (arrival free small entry))

/-- It suffices to separate the entrance ranks at any collection of
lengths meeting every pair of consecutive candidate lengths. -/
theorem copies_free (ss : ∀ i, (rows i).Nodup) (sub : ∀ i, (kept i).Sublist (rows i))
    (free : HalfBridgeFree (Before rows) K)
    (T : ℕ → Prop) (choose : ∀ j, 0 < j → j+4 ≤ K → ∃ t, T t ∧ j ≤ t ∧ t ≤ j+1)
    (cut : ∀ t, T t → Reserved rows kept t)
    (project : W → V) (steps : ∀ ⦃i x y⦄, Before copies i x y → Before kept i (project x) (project y))
    (force : ∀ ⦃R i z : Fin p⦄ ⦃x y : W⦄, x ∈ copies R → y ∈ copies i → y ∈ copies z →
      project y = project x → R ≤ i → ∀ t, T t →
      (∃ S, R ≤ S ∧ Possible rows t (project x) i S) →
      (∀ S, Possible rows t (project x) z S → S ≤ R) → x = y) :
    HalfBridgeFree (Before copies) K := by
  have safe : NoCycle kept 0 := by
    intro i x y a edge back _ _ small
    have nil := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero small)
    subst a
    cases back
    exact listBefore_ne edge rfl
  exact copies_free_spaced safe ss sub free T (by simpa using choose) cut project steps force

end OnlineReachabilityPreservers.TerminalSequence
