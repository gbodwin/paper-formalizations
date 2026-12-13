import OnlineReachabilityPreservers.WindowPairScore
import OnlineReachabilityPreservers.DetourHalf

/-! If the entrance score strictly exceeds every earlier surviving rank,
rotate a short cycle to its latest path. A reserved entrance then rules out
the return. There is no assumption about the order of the other steps. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.WindowPair.Turn
open Detour TerminalCut Finset
open scoped Classical
local notation "Before" => SourceAudit.BeforeIn
variable {p t K : ℕ} {V : Type} [LinearOrder V] {rows kept : Fin p → List V}

/-- The splice of TerminalCut.upper also excludes equality of the direct
label and the strict bound on every arrival. -/
theorem guard (ss : ∀ i, (rows i).Nodup) (sub : ∀ i, (kept i).Sublist (rows i))
    (free : HalfBridgeFree (Before rows) K) (cut : Reserved rows kept t)
    {z S : Fin p} {v y : V} {b : List (Fin p)}
    (first : Before kept z v y)
    (tail : Guarded kept (fun j x => x = v → j < S) y v b)
    (nd : (z :: b).Nodup) (small : t + b.length + 2 ≤ K)
    (possible : Possible rows t v z S) : False := by
  obtain ⟨P,a,lower,⟨len,clean,x,u,river,front,enter⟩,inactive⟩ := cut first.1 possible
  have back : Route kept v v (z :: b) := .cons first tail.route
  have apart : List.Disjoint (P :: a) (z :: b) := by
    intro j hit use
    obtain ⟨w,on⟩ := back.active use
    rw [inactive j hit] at on
    contradiction
  have simple : (P :: (a ++ z :: b)).Nodup :=
    List.nodup_append.mpr ⟨(List.nodup_cons.mp clean).2,nd,fun _ ha _ hb eq => apart ha (eq.symm ▸ hb)⟩
  let G (j : Fin p) (w : V) := w = v → j < P
  have next := listBefore_of_sublist (ss z) (sub z) first
  have step : Before rows z u y := ⟨enter.1,next.2.1,enter.2.2.trans next.2.2⟩
  have left : Guarded rows G x u a := front.mono (fun {_ _ _} h => h)
    (fun _ _ ne e => (ne e).elim)
  have right : Guarded rows G u v (z :: b) :=
    .cons ⟨step,fun eq => (listBefore_ne next eq.symm).elim⟩ (tail.mono
      (fun {j _ _} h => listBefore_of_sublist (ss j) (sub j) h)
      (fun _ _ good eq => (good eq).trans_le lower))
  obtain ⟨d,le,bridge,id,last⟩ := (left.append right).bridge
    (List.nodup_cons.mp simple).2 (List.nodup_cons.mp simple).1 river
    (show (a ++ z :: b).length+1 ≤ K by rw [List.length_append,List.length_cons]; omega)
  exact free le bridge (by rw [id]; exact last rfl)

theorem destination {v y : V} {b : List (Fin p)} (r : Route kept y v b) :
    y = v ∨ ∃ i ∈ b, v ∈ kept i := by
  induction r with
  | nil => exact .inl rfl
  | @cons i x y z a step _ ih =>
    right
    rcases ih with eq|⟨j,m,on⟩
    · exact ⟨i,by simp,eq ▸ step.2.1⟩
    exact ⟨j,List.mem_cons_of_mem i m,on⟩

theorem restrict_end {v y u : V} {b : List (Fin p)} {S : Fin p}
    (r : Route kept y u b) (early : ∀ i ∈ b, v ∈ kept i → i < S) :
    Guarded kept (fun i w => w = v → i < S) y u b := by
  induction r with
  | nil => exact .nil _
  | @cons i x y z a step _ ih =>
    exact .cons ⟨step,fun eq => early i (by simp) (eq ▸ step.2.1)⟩
      (ih fun j m => early j (List.mem_cons_of_mem i m))

theorem eliminate (ss : ∀ i, (rows i).Nodup) (sub : ∀ i, (kept i).Sublist (rows i))
    (free : HalfBridgeFree (Before rows) K) (cut : Reserved rows kept t)
    (sets : V → Finset (Fin p))
    (high : ∀ ⦃v i j⦄, v ∈ kept i → v ∈ kept j → j < i →
      rank (sets v) j < score (sets v) rows v t i)
    {l : ℕ} (short : t+l+2 ≤ K) : NoCycle kept l := by
  intro i x y a step route nd off len
  obtain ⟨z,v,w,b,first,back,size,simple,apart,latest⟩ :=
    Detour.latest (.cons step route) (List.nodup_cons.mpr ⟨off,nd⟩) (by simp)
  rw [List.length_cons] at size
  let A := b.toFinset.filter fun j => v ∈ kept j
  have ne : A.Nonempty := by
    obtain ⟨j,m,on⟩ := (destination back).resolve_left (listBefore_ne first).symm
    exact ⟨j,mem_filter.mpr ⟨List.mem_toFinset.mpr m,on⟩⟩
  let j := A.max' ne
  obtain ⟨mem,on⟩ := mem_filter.mp (show j ∈ A from max'_mem A ne)
  have bound := high first.1 on (latest j (List.mem_toFinset.mp mem))
  obtain ⟨S,hS,better⟩ := Finset.lt_sup_iff.mp (bound.trans_le (min_le_right ..))
  have earlier : j < S := lt_of_not_ge fun ge => better.not_ge (predecessor_count_mono _ ge)
  have endGuard (k) (m : k ∈ b) (atV : v ∈ kept k) : k < S :=
    lt_of_le_of_lt (le_max' A k (mem_filter.mpr ⟨List.mem_toFinset.mpr m,atV⟩)) earlier
  exact guard ss sub free cut first (restrict_end back endGuard)
    (List.nodup_cons.mpr ⟨apart,simple⟩) (by omega) (mem_filter.mp hS).2

end OnlineReachabilityPreservers.WindowPair.Turn
