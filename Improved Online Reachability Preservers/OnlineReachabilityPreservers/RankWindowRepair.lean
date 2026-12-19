import OnlineReachabilityPreservers.RankWindowExternal

/-! The identity restriction satisfies the shared-departure repair.
The extra row is disjoint from every gadget. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.RankWindows.Plan
open Finset
variable {g : Plan} {i : g.I} {x y z : g.V}


theorem lengths (g : Plan) (i : g.I) :
    (g.rows i).length = if i = g.main then g.N else if i = g.pad then g.w else 2 := by
  have a : g.main.val = 4*g.t := rfl
  have b : g.pad.val = 4*g.t+1 := rfl
  have ne : g.pad ≠ g.main := fun eq => by have := congrArg Fin.val eq;omega
  rcases g.cases_row i with rfl|rfl|⟨j,rfl|rfl|rfl|rfl⟩
  · simp [spine]
  · simp [ne,extra]
  all_goals
    simp only [left_row,right_row,out_row,back_row,List.length_cons,List.length_nil]
    simp only [Fin.ext_iff,left,right,out,back,main,pad]
    split_ifs <;> first | rfl | omega

theorem total (g : Plan) : (∑ i, (g.rows i).length) + 4 = g.N + g.w + 2*g.p := by
  have ne : g.pad ≠ g.main := fun eq => by
    have : 4*g.t+1 = 4*g.t := congrArg Fin.val eq
    omega
  have point (i : g.I) : (g.rows i).length + (if i = g.main then 2 else 0) +
      (if i = g.pad then 2 else 0) =
      (if i = g.main then g.N else 0) + (if i = g.pad then g.w else 0) + 2 := by
    rw [lengths]
    split_ifs <;> first | omega | grind
  have e := sum_congr (s₁:=univ) rfl (fun i _ => point i)
  simp only [sum_add_distrib] at e
  simp only [sum_ite_eq',mem_univ, ite_true, sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at e
  omega

theorem simple (g : Plan) (i : g.I) : (g.rows i).Nodup := by
  rcases g.cases_row i with rfl|rfl|⟨j,rfl|rfl|rfl|rfl⟩
  · rw [main_row,spine,List.nodup_ofFn]
    exact fun _ _ eq => Fin.ext (congrArg (fun x : g.V => x.val) eq)
  · rw [pad_row,extra,List.nodup_ofFn]
    intro a b eq
    exact Fin.ext (Nat.add_left_cancel (show g.N+2*g.t+a.val = g.N+2*g.t+b.val from congrArg Fin.val eq))
  all_goals
    have := g.far j
    simp [low,high,prev,sink,mid,Fin.ext_iff,N]
    omega

theorem next_pad (on : g.N+2*g.t ≤ x.val) (e : g.Step i x y) : i = g.pad := by
  apply Fin.ext
  change i.val = 4*g.t+1
  rcases shape e with f|f|⟨l,far,f⟩ <;> unfold N at on f <;> omega

theorem safe (g : Plan) (P : g.I) (z : g.V) (B : g.I) :
    ¬ SharedDeparture g.rows P z B := by
  rintro ⟨C,R,x,y,u,t,pb,pc,_,xy,yz,zu,ux,yt,zt,rb⟩
  have lr : (g.rows P).length > 2 := by
    have l := xy.2.2
    have r := yz.2.2
    have := List.idxOf_lt_length_iff.mpr yz.2.1
    omega
  rw [lengths] at lr
  have mainEq : P = g.main := by
    by_contra ne
    have p : P = g.pad := by split_ifs at lr <;> first | assumption | omega
    subst P
    exact pb (next_pad (g.on_extra yz.2.1) zu).symm
  subst P
  have zOn := (g.on_spine z).mp yz.2.1
  have other : B ≠ g.pad := by
    rintro rfl
    have := g.on_extra zu.1
    omega
  have two : (g.rows B).length = 2 := by simp [g.lengths,pb.symm,other]
  have same : u = t := by
    by_contra diff
    have lu := zu.2.2
    have lt := zt.2.2
    have eu := List.idxOf_lt_length_iff.mpr zu.2.1
    have et := List.idxOf_lt_length_iff.mpr zt.2.1
    rcases listBefore_total zu.2.1 zt.2.1 diff with l|l <;> have := l.2.2 <;> omega
  subst t
  obtain ⟨l,eq,_⟩ := from_main ((g.on_spine x).mp xy.1) pc ux
  exact rb.ne (Fin.ext ((into_mid eq yt).1.trans (into_mid eq zu).1.symm))

end OnlineReachabilityPreservers.RankWindows.Plan
