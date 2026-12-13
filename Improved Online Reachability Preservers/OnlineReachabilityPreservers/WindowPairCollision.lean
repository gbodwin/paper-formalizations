import OnlineReachabilityPreservers.WindowPairReserve
import OnlineReachabilityPreservers.TerminalCutInterval

/-! The first window accepts entrances of up to three comparisons. A second
window of length r+1 covers the rest when the gap between terminal visits
is at least g+2. The two extra inequalities pay for the uniqueness of
the internal visit and for the last possible arrival, respectively. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.WindowPair
open Detour Finset TerminalCut
local notation "Before" => SourceAudit.BeforeIn
variable {p : ℕ} {V W : Type} [LinearOrder V] [LinearOrder W]
  {rows kept : Fin p → List V} {copies : Fin p → List W}

theorem copies_free_at {K g r : ℕ} (range : K ≤ 2*g+6) (fit : K ≤ g+r+4)
    (width : r ≤ 4) (ss : ∀ i, (rows i).Nodup) (sub : ∀ i, (kept i).Sublist (rows i))
    (free : HalfBridgeFree (Before rows) K)
    (two : Reserved rows kept 2) (long : Reserved rows kept r)
    (safe : NoCycle kept g)
    (project : W → V) (steps : ∀ ⦃i x y⦄, Before copies i x y → Before kept i (project x) (project y))
    (force : ∀ ⦃R i z : Fin p⦄ ⦃x y : W⦄, x ∈ copies R → y ∈ copies i → y ∈ copies z →
      project y = project x → R ≤ i → ∀ t, (t = 2 ∨ t = r) →
      Possible rows t (project x) i R →
      (∀ S, Possible rows t (project x) z S → S ≤ R) → x = y) :
    HalfBridgeFree (Before copies) K := by
  intro d small b early
  let v := project ∘ b.vertex
  let f := Fin.last d
  let w := v (Fin.last (d+1))
  have lift {j x y} (xy : Before kept j x y) :=
    listBefore_of_sublist (ss j) (sub j) xy
  have step (j) : Before kept (b.arc j) (v j.castSucc) (v j.succ) := steps (b.arcStep j)
  have old (j) := lift (step j)
  have river : Before rows b.river (v 0) w := lift (steps b.riverStep)
  have pos (i : Fin (d+1)) (hit : v i.succ = w) : 0 < i.val := by
    by_contra! low
    have e : i = 0 := Fin.ext (by change i.val = 0; omega)
    have cmp := old i
    rw [hit,e] at cmp
    exact no_parallel_list_steps free (by omega) (b.river_ne_arc 0) river cmp
  have endVal : f.val = d := rfl
  let G (j : Fin p) (x : V) := x = w → j < b.river
  have valid (i : Fin (d+1)) : G (b.arc i) (v i.succ) := by
    intro hit
    by_contra wrong
    have low := pos i hit
    have lt : i.val < f.val := by
      by_contra! le
      exact wrong (by rw [show i = f by exact Fin.ext (by omega)]; exact early)
    have gap := spacing b.distinctArcs safe step lt hit
    have single (j : Fin (d+1)) (jh : v j.succ = w) (jl : j.val < f.val) : j.val = i.val := by
      have start := pos j jh
      rcases lt_trichotomy j.val i.val with ji|eq|ij
      · have := spacing b.distinctArcs safe step ji (jh.trans hit.symm)
        omega
      · exact eq
      have := spacing b.distinctArcs safe step ij (hit.trans jh.symm)
      have := spacing b.distinctArcs safe step jl jh
      omega
    have entrance : Possible rows i.val w (b.arc i) b.river :=
      possible_of_visit b.distinctArcs old b.river_ne_arc river (by omega) hit
        (fun j ji jh => ji.ne (single j jh (ji.trans lt)))
    let z : Fin (d+1) := ⟨i.val+1,by omega⟩
    have first : Before kept (b.arc z) w (v z.succ) := by
      have tmp : Before kept (b.arc z) (v i.succ) (v z.succ) := step z
      rwa [hit] at tmp
    obtain ⟨u,back,nd,len,use⟩ := segment (v := v) b.distinctArcs (i.val+2) (d+1)
      (by omega) le_rfl (G := G) (rows := kept) (fun j lo _ => ⟨step j,by
        intro jh
        rcases lt_or_ge j.val f.val with jl|jl
        · have := single j jh jl
          omega
        rw [show j = f by exact Fin.ext (by omega)]
        exact early⟩)
    have clean : (b.arc z :: u).Nodup := by
      refine List.nodup_cons.mpr ⟨?_,nd⟩
      intro mem
      obtain ⟨j,lo,_,e⟩ := use _ mem
      have : j.val = i.val+1 := congrArg Fin.val (b.distinctArcs e)
      omega
    let t := if i.val ≤ 2 then 2 else r
    have tt : i.val ≤ t ∧ t ≤ i.val+1 := by unfold t; split <;> omega
    have either : t = 2 ∨ t = r := by unfold t; split <;> omega
    have cut : Reserved rows kept t := by rcases either with e|e <;> rw [e] <;> assumption
    have lower : Possible rows t w (b.arc i) b.river := by
      obtain ⟨a,len,rest⟩ := entrance
      exact ⟨a,len.trans tt.1,rest⟩
    have top (S) (r : Possible rows t w (b.arc z) S) : S ≤ b.river :=
      upper ss sub free cut first back clean (by omega) r
    have eq := force b.riverStep.2.1 (b.arcStep i).2.1 (b.arcStep z).1 hit
      (le_of_not_gt wrong) t either lower top
    have : d+1 = i.val+1 := congrArg Fin.val (b.distinctVertices eq)
    omega
  have walk := HalfCrossing.guarded_steps (rows := rows) (G := G) v b.arc
    (fun j => ⟨old j,valid j⟩)
  have absent : b.river ∉ List.ofFn b.arc := by
    intro mem
    obtain ⟨j,eq⟩ := List.mem_ofFn.mp mem
    exact b.river_ne_arc j eq.symm
  obtain ⟨m,le,bridge,eq,last⟩ := walk.bridge (List.nodup_ofFn.mpr b.distinctArcs)
    absent river (by rw [List.length_ofFn]; omega : (List.ofFn b.arc).length+1 ≤ K)
  exact free le bridge (by rw [eq]; exact last rfl)

theorem copies_free (ss : ∀ i, (rows i).Nodup) (sub : ∀ i, (kept i).Sublist (rows i))
    (free : HalfBridgeFree (Before rows) 9)
    (two : Reserved rows kept 2) (three : Reserved rows kept 3)
    (safe : NoCycle kept 2)
    (project : W → V) (steps : ∀ ⦃i x y⦄, Before copies i x y → Before kept i (project x) (project y))
    (force : ∀ ⦃R i z : Fin p⦄ ⦃x y : W⦄, x ∈ copies R → y ∈ copies i → y ∈ copies z →
      project y = project x → R ≤ i → ∀ t, (t = 2 ∨ t = 3) →
      Possible rows t (project x) i R →
      (∀ S, Possible rows t (project x) z S → S ≤ R) → x = y) :
    HalfBridgeFree (Before copies) 9 :=
  copies_free_at (by decide) (by decide) (by decide) ss sub free two three safe project
    @steps @force

end OnlineReachabilityPreservers.WindowPair
