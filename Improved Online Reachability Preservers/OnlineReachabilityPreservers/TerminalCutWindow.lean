import OnlineReachabilityPreservers.TerminalCutReserve
import OnlineReachabilityPreservers.HalfSixTerminalScore

/-! Compare a reserved entrance with a return made of surviving rows. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.TerminalCut
open Detour Finset
open scoped Classical
local notation "Before" => SourceAudit.BeforeIn
variable {p t K : ℕ} {V : Type} [LinearOrder V] {rows kept : Fin p → List V}

theorem upper (ss : ∀ i, (rows i).Nodup) (sub : ∀ i, (kept i).Sublist (rows i))
    (free : HalfBridgeFree (Before rows) K) (cut : Reserved rows kept t)
    {z R S : Fin p} {v y : V} {b : List (Fin p)}
    (first : Before kept z v y)
    (tail : Guarded kept (fun j x => x = v → j < R) y v b)
    (nd : (z :: b).Nodup) (small : t + b.length + 2 ≤ K)
    (possible : Possible rows t v z S) : S ≤ R := by
  obtain ⟨P,a,lower,⟨len,clean,x,u,river,front,enter⟩,inactive⟩ := cut first.1 possible
  have back : Route kept v v (z :: b) := .cons first tail.route
  have apart : List.Disjoint (P :: a) (z :: b) := by
    intro j hit use
    obtain ⟨w,on⟩ := back.active use
    rw [inactive j hit] at on
    contradiction
  have simple : (P :: (a ++ z :: b)).Nodup :=
    List.nodup_append.mpr ⟨(List.nodup_cons.mp clean).2,nd,fun _ ha _ hb eq => apart ha (eq.symm ▸ hb)⟩
  by_contra! gt
  let G (j : Fin p) (w : V) := w = v → j < P
  have next := listBefore_of_sublist (ss z) (sub z) first
  have step : Before rows z u y := ⟨enter.1,next.2.1,enter.2.2.trans next.2.2⟩
  have left : Guarded rows G x u a := front.mono (fun {_ _ _} h => h)
    (fun _ _ ne e => (ne e).elim)
  have right : Guarded rows G u v (z :: b) :=
    .cons ⟨step,fun eq => (listBefore_ne next eq.symm).elim⟩ (tail.mono
      (fun {j _ _} h => listBefore_of_sublist (ss j) (sub j) h)
      (fun _ _ good eq => (good eq).trans_le (gt.le.trans lower)))
  obtain ⟨d,le,bridge,id,last⟩ := (left.append right).bridge
    (List.nodup_cons.mp simple).2 (List.nodup_cons.mp simple).1 river
    (show (a ++ z :: b).length+1 ≤ K by rw [List.length_append,List.length_cons]; omega)
  exact free le bridge (by rw [id]; exact last rfl)

/-- If both values lie on opposite sides of the river's rank, a shared
copy for the two incidences forces the river into the same copy. -/
def Separates (P : Fin p → Fin p → Prop) (s : Finset (Fin p)) (tag : Fin p → ℕ) : Prop :=
  ∀ ⦃R i z⦄, R ∈ s → i ∈ s → z ∈ s → P i R → (∀ S, P z S → S ≤ R) →
    tag i = tag z → tag R = tag i

theorem partition (P : Fin p → Fin p → Prop) (s : Finset (Fin p)) {D : ℕ} (pos : 0 < D) :
    ∃ u ⊆ s, s.card ≤ 5 * u.card ∧ ∃ tag : Fin p → ℕ,
      (∀ i, tag i < 2 * (s.card / D) + 1) ∧
      (∀ k, (u.filter fun i => tag i = k).card ≤ D) ∧ Separates P u tag := by
  let B := Fin (s.card / D + 1)
  let arrival (i : Fin p) : B := ⟨(predecessors s i).card / D,
    Nat.lt_succ_of_le (Nat.div_le_div_right (card_filter_le _ _))⟩
  let score (i : Fin p) : B := (univ.filter (P i)).sup arrival
  have window (i z R) (hit : P i R) (top : ∀ S, P z S → S ≤ R) (eq : score i = score z) :
      arrival R = score i := by
    apply le_antisymm (le_sup (f := arrival) (mem_filter.mpr ⟨mem_univ _,hit⟩))
    change score i ≤ arrival R
    rw [eq]
    apply Finset.sup_le
    intro j hj
    exact Fin.le_iff_val_le_val.mpr (Nat.div_le_div_right
      (predecessor_count_mono s (top j (mem_filter.mp hj).2)))
  obtain ⟨u,sub,large,choice⟩ := exists_fifth_equal_or_cut s arrival score
  refine ⟨u,sub,large,?_⟩
  rcases choice with near | far
  · refine ⟨fun i => (arrival i).val,fun i => ?_,?_,?_⟩
    · change (arrival i).val < 2 * (s.card / D) + 1
      have := (arrival i).isLt
      omega
    · intro k
      exact (card_le_card (show (u.filter fun i => (arrival i).val = k) ⊆ orderBlock s D k from
        fun i hi => mem_filter.mpr ⟨sub (mem_filter.mp hi).1,(mem_filter.mp hi).2⟩)).trans
        (orderBlock_card s pos k)
    intro R i z _ late start hit top eq
    have same : score i = score z := by
      rw [← near _ late,← near _ start]
      exact Fin.ext eq
    exact congrArg Fin.val ((window i z R hit top same).trans (near _ late).symm)
  obtain ⟨tag,bound,fit,same⟩ := exists_bounded_score_bins sub pos score
  refine ⟨tag,bound,fit,?_⟩
  intro R i z river late _ hit top eq
  exact (far _ river _ late (window i z R hit top (same _ _ eq))).elim

end OnlineReachabilityPreservers.TerminalCut
