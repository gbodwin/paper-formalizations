import Payment
namespace Better.Balls
open Finset
universe u
variable {V : Type u} [Fintype V] {G H : SimpleGraph V} {a b D E K F Q Z T : ℕ}
  {I : Initial G H a b D E K F Q Z} {P : Ledger V} {xs : List (V × V)}

def Within (I : Initial G H a b D E K F Q Z) (T : ℕ) (P : Ledger V) (p : V × V) :=
  Free G I.B p.1 → Free G I.B p.2 → ∀ n : ℕ, G.edist p.1 p.2 = n →
    Price G H P p.1 p.2 (n+T)

/-- The head of the list is the most recently processed query.
Ineligible and unreachable queries are inert. No ordering restriction. -/
inductive Checked (I : Initial G H a b D E K F Q Z) (T : ℕ) :
    List (V × V) → Ledger V → Prop
  | start : Checked I T [] (fun _ => ∅)
  | skip {P xs p} (run : Checked I T xs P) (ok : Within I T P p) : Checked I T (p::xs) P
  | buy {P xs x y n} (run : Checked I T xs P) (t : Track I x y n)
      (fx : Free G I.B x) (fy : Free G I.B y) (av : t.Avoid)
      (fail : ¬Price G H P x y (n+T)) : Checked I T ((x,y)::xs) (t.buy P)

theorem checks_exist (I : Initial G H a b D E K F Q Z) (T : ℕ) (hb : 0 < b) (qs : List (V × V)) :
    ∃ P, Checked I T qs P := by
  induction qs with
  | nil => exact ⟨_,.start⟩
  | cons p qs ih =>
    obtain ⟨P,run⟩ := ih
    by_cases h : Within I T P p
    · exact ⟨_,.skip run h⟩
    unfold Within at h
    push Not at h
    obtain ⟨fx,fy,n,d,viol⟩ := h
    obtain ⟨t,av⟩ := choose_track I hb fx fy d
    exact ⟨_,.buy run t fx fy av viol⟩

theorem Checked.service (run : Checked I T xs P) :
    ∀ p ∈ xs, Within I T P p := by
  induction run with
  | start => simp
  | skip _ ok ih =>
    intro p hp
    rcases List.mem_cons.mp hp with rfl|h
    · exact ok
    exact ih p h
  | @buy P xs x y n prev t _ _ _ _ ih =>
    intro p hp
    rcases List.mem_cons.mp hp with rfl|h
    · intro _ _ m d
      have eq : n = m := by exact_mod_cast t.dist.symm.trans d
      exact (t.fixed P).weaken (by omega)
    exact fun fx fy m d => (ih p h fx fy m d).mono (t.buy_mono P)

theorem Checked.generated (run : Checked I T xs P) (large : allowance b D F ≤ T) :
    ∃ W : OrderPlan I, Generated I W P := by
  obtain ⟨W,eq⟩ := plan_for I (fun _ => 0)
  refine ⟨W,?_⟩
  induction run with
  | start => exact .empty
  | skip _ _ ih => exact ih
  | buy _ t fx fy av fail ih =>
    exact .buy ih t fx fy (by rw [eq]) av
      (fun p => fail (p.weaken (Nat.add_le_add_left large _)))

theorem Checked.realize {J : SimpleGraph V} (run : Checked I T xs P)
    (done : ∀ p, p ∈ xs) (le : J ≤ G)
    (pay : ∀ c, ∀ p ∈ P c, J.edist p.1 p.2 ≤ G.edist p.1 p.2) :
    Spans G (H ⊔ J) (2*radiusCost b D + T) := by
  have ij : H ≤ H ⊔ J := le_sup_left
  have lj : J ≤ H ⊔ J := le_sup_right
  have realized (c) (p) (h : p ∈ P c) : (H ⊔ J).edist p.1 p.2 ≤ G.edist p.1 p.2 :=
    (SimpleGraph.edist_anti lj).trans (pay c p h)
  apply lemma_nineteen (B := I.B) (D := radiusCost b D) (A := T) (sup_le I.sub le)
  · intro c r hc u v hu hv
    exact (SimpleGraph.edist_anti ij).trans (I.guardB c r hc u v hu hv)
  · intro c r hc x hx y hy
    exact (SimpleGraph.edist_anti ij).trans (I.cheapB c r hc x hx y hy)
  intro x y fx fy
  by_cases hr : G.Reachable x y
  · obtain ⟨w,e⟩ := hr.exists_walk_length_eq_edist
    have p := run.service (x,y) (done _) fx fy w.length e.symm
    rw [← e,← Nat.cast_add]
    exact p.realize ij realized
  rw [SimpleGraph.edist_eq_top_of_not_reachable hr,top_add]
  exact le_top

theorem Checked.cost {L : ℕ} {I : Initial G H a b D E L F (b*E) (b^2*E)}
    (run : Checked I T xs P) (large : allowance b D F ≤ T) (conj : Conjecture.{u} K)
    (hb : 0 < b) (he : 0 < E) :
    ∃ J : SimpleGraph V, J ≤ G ∧
      (J.edgeSet.ncard:ℝ) ≤ (2*K:ℝ)*4^a*Fintype.card V +
        (8*K:ℝ)*4^a*((Fintype.card V:ℝ)^(5/3:ℝ)/(((b:ℝ)^3)^(14/9:ℝ)*E)) ∧
      (∀ c, ∀ p ∈ P c, J.edist p.1 p.2 = G.edist p.1 p.2) ∧
      ((∀ p, p ∈ xs) → Spans G (H ⊔ J) (2*radiusCost b D+T)) := by
  obtain ⟨W,h⟩ := run.generated large
  obtain ⟨J,sub,cost,paid⟩ := h.printed_twenty_four conj hb he
  rw [expand_payment] at cost
  exact ⟨J,sub,cost,fun c p hp => le_antisymm (paid c p hp) (SimpleGraph.edist_anti sub),
    fun done => run.realize done sub paid⟩
end Better.Balls
