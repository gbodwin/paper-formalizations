import OnlineReachabilityPreservers.TerminalCutWindow

/-! Bounds on two visits to a terminal along a chain of distinct rows. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.TerminalCut
open Detour
local notation "Before" => SourceAudit.BeforeIn
variable {V : Type} [LinearOrder V] {d p h : ℕ} {rows : Fin p → List V}
  {v : Fin (d+2) → V} {r : Fin (d+1) → Fin p}

theorem segment (nd : Function.Injective r) (a b : ℕ) (ab : a ≤ b) (last : b ≤ d+1)
    {G : Fin p → V → Prop} (steps : ∀ j : Fin (d+1), a ≤ j.val → j.val < b →
      Before rows (r j) (v j.castSucc) (v j.succ) ∧ G (r j) (v j.succ)) :
    ∃ u, Guarded rows G (v ⟨a,by omega⟩) (v ⟨b,by omega⟩) u ∧ u.Nodup ∧
      u.length = b-a ∧ ∀ i ∈ u, ∃ j, a ≤ j.val ∧ j.val < b ∧ r j = i := by
  let l := b-a
  let atV (j : Fin (l+1)) : Fin (d+2) := ⟨a+j.val,by unfold l at j; omega⟩
  let atR (j : Fin l) : Fin (d+1) := ⟨a+j.val,by unfold l at j; omega⟩
  have walk := HalfCrossing.guarded_steps (rows := rows) (G := G) (v ∘ atV) (r ∘ atR)
    (fun j => steps (atR j) (Nat.le_add_right _ _)
      (show a+j.val < b by unfold l at j; omega))
  have stop : atV (Fin.last l) = ⟨b,by omega⟩ :=
    Fin.ext (show a+l = b by unfold l; omega)
  rw [Function.comp_apply,Function.comp_apply,stop] at walk
  refine ⟨_,walk,List.nodup_ofFn.mpr (nd.comp ?_),List.length_ofFn,?_⟩
  · exact fun i j e => Fin.ext (Nat.add_left_cancel
      (show a+i.val = a+j.val from congrArg Fin.val e))
  intro i hi
  obtain ⟨j,e⟩ := List.mem_ofFn.mp hi
  exact ⟨atR j,Nat.le_add_right _ _,show a+j.val < b by unfold l at j; omega,e⟩

theorem spacing (nd : Function.Injective r) (safe : NoCycle rows h)
    (step : ∀ j, Before rows (r j) (v j.castSucc) (v j.succ))
    {a b : Fin (d+1)} (lt : a.val < b.val) (eq : v a.succ = v b.succ) :
    a.val + h + 2 ≤ b.val := by
  let j : Fin (d+1) := ⟨a.val+1,by omega⟩
  obtain ⟨u,walk,simple,len,use⟩ := segment (v := v) nd (a.val+2) (b.val+1)
    (by omega) (by omega) (rows := rows) (G := fun _ _ => True) (fun q _ _ => ⟨step q,trivial⟩)
  have back : Route rows (v j.succ) (v b.succ) u := walk.route
  rw [← eq] at back
  by_contra! tooClose
  refine safe (step j) back simple ?_ (by omega)
  intro mem
  obtain ⟨q,lo,_,hit⟩ := use (r j) mem
  have : q.val = a.val+1 := congrArg Fin.val (nd hit)
  omega

theorem possible_of_visit (nd : Function.Injective r)
    (step : ∀ j, Before rows (r j) (v j.castSucc) (v j.succ))
    {R : Fin p} (off : ∀ j, R ≠ r j) (river : Before rows R (v 0) (v (Fin.last (d+1))))
    {i : Fin (d+1)} {t : ℕ} (small : i.val ≤ t)
    (hit : v i.succ = v (Fin.last (d+1)))
    (first : ∀ j : Fin (d+1), j.val < i.val → v j.succ ≠ v (Fin.last (d+1))) :
    Possible rows t (v (Fin.last (d+1))) (r i) R := by
  obtain ⟨a,walk,simple,len,use⟩ := segment (v := v) nd 0 i.val (by omega) (by omega)
    (rows := rows) (G := fun _ y => y ≠ v (Fin.last (d+1)))
    (fun j _ lt => ⟨step j,first j lt⟩)
  have on := step i
  rw [hit] at on
  refine ⟨a,by omega,?_,_,_,river,walk,on⟩
  refine List.nodup_cons.mpr ⟨?_,List.nodup_cons.mpr ⟨?_,simple⟩⟩
  · intro occ
    rcases List.mem_cons.mp occ with eq|mem
    · exact off i eq.symm
    obtain ⟨j,_,lt,e⟩ := use _ mem
    exact lt.ne (congrArg Fin.val (nd e))
  intro mem
  obtain ⟨j,_,_,e⟩ := use _ mem
  exact off j e.symm

end OnlineReachabilityPreservers.TerminalCut
