import Better.FirstLast
namespace Better.Balls
open Finset
universe u
variable {V : Type u} [Fintype V] {G : SimpleGraph V} {x y : V}
  {K E N : ℕ}

theorem component_bound (reach : G.Reachable x y) : G.edist x y ≤ ↑(Fintype.card V) := by
  obtain ⟨w,h⟩ := reach.exists_isPath
  exact w.edist_le.trans (ENat.natCast_le_natCast.mpr h.length_lt.le)

/-- A linear-size starting graph with a deliberately coarse error.
This is enough for the first/last-cluster argument. -/
theorem forest (G : SimpleGraph V) :
    ∃ J : SimpleGraph V, Spans G J (2*Fintype.card V) ∧
      J.edgeSet.ncard ≤ 4*Fintype.card V := by
  classical
  let n := Fintype.card V
  obtain ⟨S,R,rad,cover,mass⟩ := lemma_thirteen G n 1 (by decide)
  choose T sub size dist using fun v => tree G v (2*R v)
  let J := ⨆ v ∈ S, T v
  refine ⟨J,⟨iSup₂_le (fun v _ => sub v),?_⟩,?_⟩
  · intro u v
    by_cases conn : G.Reachable u v
    case neg =>
      rw [SimpleGraph.edist_eq_top_of_not_reachable conn,top_add]
      exact le_top
    obtain ⟨c,hc,cu⟩ := cover u
    obtain ⟨d,hd,_,eq⟩ := rad c hc
    have nr : n ≤ R c := by rw [eq]; exact (Nat.le_mul_of_pos_right _ hd).trans (by omega)
    have reach : G.Reachable c u := SimpleGraph.reachable_of_edist_ne_top
      (ne_top_of_le_ne_top (ENat.natCast_ne_top _) (in_ball.mp cu))
    have vu : G.edist c v ≤ n := component_bound (reach.trans conn)
    have cv := in_ball.mpr (vu.trans (ENat.natCast_le_natCast.mpr (show n ≤ 2*R c by omega)))
    have uc : (T c).edist u c ≤ n := by
      rw [SimpleGraph.edist_comm,dist c u (ball_mono (by omega) cu)]
      exact component_bound reach
    have cv' := (dist c v cv).le.trans vu
    have inc : T c ≤ J := le_iSup₂_of_le c hc le_rfl
    exact (SimpleGraph.edist_anti inc).trans ((combine uc cv' (show n+n ≤ 2*n by omega)).trans
      (le_add_self))
  · apply (union_bound S T).trans
    rw [pow_one] at mass
    exact (sum_le_sum (fun v _ => size v)).trans mass

theorem coarse_internal (hk : 4 ≤ K) (he : 0 < E) :
    Internal.{u} N K (2*N*E) E := by
  intro W inst G le
  obtain ⟨J,span,size⟩ := forest G
  refine ⟨J,_,span,size.trans (Nat.mul_le_mul_right _ (hk.trans (Nat.le_mul_of_pos_right _ he))),?_⟩
  let n := Fintype.card W
  by_cases z : n = 0
  · change (2*n)^2*E ≤ (2*N*E)^2*n
    simp [z]
  have hn : 0 < n := Nat.pos_of_ne_zero z
  exact (Nat.mul_le_mul (Nat.pow_le_pow_left (Nat.mul_le_mul_left 2 le) 2)
    (Nat.le_self_pow (by decide : 2 ≠ 0) E)).trans (by
      rw [← mul_pow]
      exact Nat.le_mul_of_pos_right _ hn)

theorem budget_cube (b E : ℕ) (he : 0 < E) : Budget.{u} (4+E^2) E b := by
  intro W inst G P hp _
  obtain ⟨H,le,eq,cost⟩ := small_pairs G P
  refine ⟨H,le,eq,cost.trans ?_⟩
  let n := Fintype.card W
  have base : n ≤ 4*E*n := Nat.le_mul_of_pos_left _ (by omega)
  exact (Nat.add_le_add base hp).trans (by unfold n; ring_nf; exact le_rfl)

theorem edge_limit (G : SimpleGraph V) : G.edgeSet.ncard ≤ (Fintype.card V)^2 := by
  classical
  have sub : G.edgeSet ⊆ (fun p : V × V => s(p.1,p.2)) '' (univ : Finset (V × V)) := by
    intro e
    induction e using Sym2.inductionOn with
    | _ x y => exact fun _ => ⟨(x,y),mem_univ _,rfl⟩
  have h := (Set.ncard_le_ncard sub).trans Set.ncard_image_le
  simpa only [Set.ncard_coe_finset,card_univ,Fintype.card_prod,sq] using h
end Better.Balls
