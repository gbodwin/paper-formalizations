import OnlineReachabilityPreservers.NineFanGrid

/-! Every panel forces four earlier paths through its marked vertex.
The two chosen arrivals alternate with the two rivers in path order. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.NineFan
open Finset Detour TerminalCut TerminalNine Comparison
local notation "Before" => SourceAudit.BeforeIn
variable {n p h t : ℕ} {rows part : Family n p} {i R S : Fin p} {v x u y : Fin n}
  {a b : List (Fin p)}

private theorem raise_guard {z : Fin n}
    (route : Guarded rows (fun j w => w = v → j < S) y z b)
    (bound : ∀ j ∈ b, j < S → (∃ w, Before rows j w v) → j < R) :
    Guarded rows (fun j w => w = v → j < R) y z b := by
  induction route with
  | nil => exact .nil _
  | @cons j x u y b step _ ih =>
    refine .cons ⟨step.1,fun eq => bound _ List.mem_cons_self (step.2 eq) ⟨x,?_⟩⟩
      (ih fun _ m => bound _ (List.mem_cons_of_mem _ m))
    exact eq ▸ step.1

theorem between (free : HalfBridgeFree (Before rows) 9)
    (arr : Entrance rows t v i R a) (ret : Loop rows i v S h b)
    (apart : List.Disjoint (R::a) b) (small : t + h + 1 ≤ 9) :
    ∃ j ∈ b, R < j ∧ j < S ∧ ∃ z, Before rows j z v := by
  obtain ⟨size,nd,x,u,river,front,enter⟩ := arr
  obtain ⟨y,go,back,one,len⟩ := ret
  by_contra no
  let G (j : Fin p) (z : Fin n) := z = v → j < R
  have first : Guarded rows G x u a :=
    front.mono (fun _ _ _ h => h) (fun _ _ ne eq => (ne eq).elim)
  have middle : Before rows i u y ∧ G i y :=
    ⟨⟨enter.1,go.2.1,enter.2.2.trans go.2.2⟩,fun eq => (listBefore_ne go eq.symm).elim⟩
  have last : Guarded rows G y v b := by
    apply raise_guard back
    intro j hit before endpt
    have diff : R ≠ j := fun eq => apart List.mem_cons_self (eq.symm ▸ hit)
    exact lt_of_le_of_ne (le_of_not_gt fun lt => no ⟨j,hit,lt,before,endpt⟩) diff.symm
  obtain ⟨off,clean⟩ := List.nodup_cons.mp (join_clean nd one apart)
  have count : (a ++ i::b).length+1 ≤ 9 := by
    rw [List.length_append,List.length_cons]
    omega
  obtain ⟨d,le,B,id,early⟩ := (first.append (.cons middle last)).bridge clean off river count
  exact free le B (by rw [id];exact early rfl)

theorem Good.alternate {P : Fin p} {g : Panel p}
    (good : Good rows i v P g) (free : HalfBridgeFree (Before rows) 9) :
    ∃ j ∈ g.six, ∃ k ∈ g.four,
      g.short < j ∧ j < P ∧ P ≤ g.river ∧ g.river < k ∧ k < i ∧
      (∃ z, Before rows j z v) ∧ (∃ z, Before rows k z v) := by
  have clean := (List.nodup_cons.mp good.clean).2
  unfold Panel.external at clean
  obtain ⟨left,_,last⟩ := List.nodup_append.mp clean
  have gap := (List.nodup_append.mp left).2.2
  obtain ⟨j,hit,lower,high,on⟩ := between free good.small good.closing
    (fun x a b => last _ (List.mem_append_left _ (List.mem_append_right _ b)) _ a rfl) (by decide)
  obtain ⟨k,use,above,prior,mem⟩ := between free good.entry good.early
    (fun x a b => gap x (List.mem_append_left _ a) x b rfl) (by decide)
  exact ⟨j,hit,k,use,lower,high,good.high,above,prior,on,mem⟩


/-- Distinct panels provide disjoint sets of four paths preceding i. -/
theorem Grid.rank (g : Grid rows i v t) (free : HalfBridgeFree (SourceAudit.BeforeIn rows) 9) :
    4*t ≤ (univ.filter (fun j => j < i ∧ v ∈ rows j)).card := by
  classical
  obtain ⟨P,F,ok,sep,_⟩ := g
  choose j use k member bound using fun a => (ok a).alternate free
  let T (a : Fin t) : Finset (Fin p) := {(F a).short,j a,(F a).river,k a}
  have size (a) : (T a).card = 4 := by
    obtain ⟨ab,bc,cd,de,_⟩ := bound a
    have bd := bc.trans_le cd
    unfold T
    rw [card_insert_of_notMem,card_insert_of_notMem,card_insert_of_notMem,card_singleton]
    all_goals simp only [mem_insert,mem_singleton];omega
  have incl (a : Fin t) : T a ⊆ (F a).external.toFinset := by
    intro b m
    simp only [T,mem_insert,mem_singleton] at m
    rcases m with rfl|rfl|rfl|rfl
    · simp [Panel.external]
    · exact List.mem_toFinset.mpr (six_mem (use a))
    · exact List.mem_toFinset.mpr (front_mem List.mem_cons_self)
    · simp [Panel.external,member a]
  have dis : Set.PairwiseDisjoint (univ : Finset (Fin t)) T := by
    intro a _ b _ ne
    apply Finset.disjoint_left.mpr
    intro x ha hb
    exact sep ne (List.mem_toFinset.mp (incl a ha)) (List.mem_toFinset.mp (incl b hb))
  have sub : univ.biUnion T ⊆ univ.filter (fun j => j < i ∧ v ∈ rows j) := by
    intro x m
    obtain ⟨a,_,hit⟩ := mem_biUnion.mp m
    obtain ⟨ab,bc,cd,de,ei,⟨_,on⟩,⟨_,atK⟩⟩ := bound a
    obtain ⟨_,_,_,_,small,_⟩ := (ok a).small
    obtain ⟨_,_,_,_,big,_⟩ := (ok a).entry
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    simp only [T,mem_insert,mem_singleton] at hit
    rcases hit with rfl|rfl|rfl|rfl
    · exact ⟨by omega,small.2.1⟩
    · exact ⟨by omega,on.2.1⟩
    · exact ⟨by omega,big.2.1⟩
    exact ⟨ei,atK.2.1⟩
  have enough := card_le_card sub
  rw [card_biUnion dis] at enough
  simpa [size,Nat.mul_comm] using enough

end OnlineReachabilityPreservers.NineFan
