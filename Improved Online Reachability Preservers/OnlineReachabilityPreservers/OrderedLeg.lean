import OnlineReachabilityPreservers.OrderedTrail

/-! A return to a lower block permits reversal to any intermediate
position, with two independent choices of auxiliary paths. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.OrderedExpansion
open Finset Detour
local notation "Before" => SourceAudit.BeforeIn
variable {n p h k W : ℕ} {rows mid kept : Fin p → List (Fin n)}
  {i j a b c d : Fin p} {x y z t u v : Fin n}

structure Leg (rows mid kept : Fin p → List (Fin n)) (h : ℕ) (i : Fin p) (x y : Fin n) : Prop where
  step : Before kept i x y
  flip : ∀ q : ℕ, q ≤ 1 → ∀ ⦃P t u⦄, t ∈ kept P → u ≠ t → u ∈ kept i →
    (kept i).idxOf x ≤ (kept i).idxOf u →
      Trail rows mid kept t y u [q,i.val+2] (h+1)

theorem Leg.shorten (e : Leg rows mid kept h i x y) (step : Before kept i u y)
    (le : (kept i).idxOf x ≤ (kept i).idxOf u) : Leg rows mid kept h i u y :=
  ⟨step,fun q b _ _ _ on ne m a => e.flip q b on ne m (le.trans a)⟩

theorem legs (ss : ∀ i, (rows i).Nodup)
    (sm : ∀ i, (mid i).Sublist (rows i)) (sk : ∀ i, (kept i).Sublist (mid i))
    (first : Reserve rows mid h) (second : Reserve mid kept h)
    (step : Before kept i x y) (same : HalfCrossing.block kept W i x = HalfCrossing.block kept W i y)
    (cross : HalfCrossing.Cross kept W i y h) : Leg rows mid kept h i x y := by
  refine ⟨step,?_⟩
  intro q small P t u on ne hit le _
  obtain ⟨v,a,path,nd,off,len,m,lt⟩ := cross
  rw [← same] at lt
  have vx : (kept i).idxOf v < (kept i).idxOf x :=
    lt_of_not_ge fun ge => lt.not_ge (Nat.div_le_div_right ge)
  have vy : Before kept i v y := ⟨m,step.2.1,vx.trans step.2.2⟩
  have vu : Before kept i v u := ⟨m,hit,vx.trans_le le⟩
  have simple (j) := (sm j).nodup (ss j)
  rcases (show q = 0 ∨ q = 1 by omega) with rfl|rfl
  · obtain ⟨b,r,clean,cost,dead⟩ :=
      first (listBefore_of_sublist (simple i) (sk i) vy) (path.lift simple sk) nd off len
        ((sk _).subset on) (listBefore_of_sublist (simple i) (sk i) vu) ne
    refine ⟨b,r,clean,cost,?_⟩
    intro j hj
    rcases dead j hj with rfl | empty
    · simp [active (mid := mid) step.1]
    have out : kept j = [] := List.eq_nil_of_sublist_nil (empty ▸ sk j)
    simp [code,out,empty]
  obtain ⟨b,r,clean,cost,dead⟩ := second vy path nd off len on vu ne
  refine ⟨b,r.mono (fun j _ _ a => listBefore_of_sublist (ss j) (sm j) a)
    (fun _ _ e => e),clean,cost,?_⟩
  intro j hj
  rcases dead j hj with rfl | empty
  · simp [active (mid := mid) step.1]
  obtain ⟨w,mem⟩ := r.route.active hj
  have live : mid j ≠ [] := by intro e; rw [e] at mem; contradiction
  simp [code,empty,live]

end OnlineReachabilityPreservers.OrderedExpansion
