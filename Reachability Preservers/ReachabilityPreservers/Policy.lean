import ReachabilityPreservers.Flow

namespace ReachabilityPreservers.Density
open Finset
variable {V : Type*} [LinearOrder V] [Fintype V] {G P H : Graph V} {d F : ℕ}

/-- An adaptive deterministic rule, e.g. after fixing the randomness. -/
structure Policy (V : Type*) where
  short : Graph V → Graph V
  roots : Graph V → V → Graph V

def Policy.menu (a : Policy V) (Q : Graph V) := options (a.short Q) (a.roots Q)

def Policy.count (a : Policy V) (G : Graph V) : ℕ → Graph V → ℕ
  | 0, _ => 0
  | f+1, Q => if Q = ∅ then 0 else
    let L := a.menu Q
    L.length + a.count G f (Q \ served Q (best G Q L))

theorem Policy.total (a : Policy V) (G P : Graph V) :
    a.count G P.card (active G P) ≤ (Fintype.card V+1)*Fintype.card V^2 := by
  have u (f : ℕ) (Q : Graph V) : a.count G f Q ≤ (Fintype.card V+1)*f := by
    induction f generalizing Q with
    | zero => simp [count]
    | succ f ih =>
      rw [count,Nat.mul_succ,add_comm]
      split
      · exact Nat.zero_le _
      exact Nat.add_le_add (ih _) (option_count (a.short Q) (a.roots Q)).le
  apply (u _ _).trans
  exact Nat.mul_le_mul_left _ (by simpa [sq] using card_le_univ P)

def Policy.history (a : Policy V) (G P : Graph V) :=
  trace G a.menu P.card (active G P)

theorem Policy.inspected (a : Policy V) (G P : Graph V) {R : Graph V}
    (h : R ∈ a.history G P) : R ⊆ active G P ∧ R.Nonempty := by
  have b (f : ℕ) (Q : Graph V) (m : R ∈ trace G a.menu f Q) : R ⊆ Q ∧ R.Nonempty := by
    induction f generalizing Q with
    | zero => simp [trace] at m
    | succ f ih =>
      by_cases e : Q = ∅
      · simp [trace,e] at m
      simp only [trace,e,↓reduceIte,List.mem_cons] at m
      rcases m with rfl|w
      · exact ⟨by rfl,nonempty_iff_ne_empty.mpr e⟩
      exact ⟨(ih _ w).1.trans sdiff_subset,(ih _ w).2⟩
  exact b _ _ h

def Policy.certified (a : Policy V) (G P H : Graph V) (d F : ℕ) :=
  ∀ Q ∈ a.history G P,
    cheap G H Q d (Search.tuning (Fintype.card V)) F (a.short Q) ∧
    dense G H Q d (Search.tuning (Fintype.card V)) F (a.roots Q)

def Policy.services (a : Policy V) (G P : Graph V) (F : ℕ) :=
  ∀ Q ∈ a.history G P,
    rounded G Q (depth (Fintype.card V)) (Search.tuning (Fintype.card V)) F (a.short Q) ∧
    rooted G Q F (a.roots Q)

theorem live_path (ok : Preserves G H P) {p : V × V} (m : p ∈ active G P) :
    Reach H p.1 p.2 := by
  obtain ⟨t,_⟩ := mem_filter.mp m
  exact ok.2 p (mem_filter.mp t).1 ((Search.from_spec _ _ _).mp (mem_filter.mp t).2)

def factor (n F : ℕ) := 8*F*(2*bits n+1)

theorem Policy.guarantee {a : Policy V} (pr : Preserves G H P) (pos : 0 < d)
    (h : a.certified G P H d F) :
    Preserves G (solve G P a.menu) P ∧
    (solve G P a.menu).card ≤ factor (Fintype.card V) F*Search.tuning (Fintype.card V)*H.card := by
  let n := Fintype.card V
  have s : ∀ Q ∈ trace G a.menu P.card (active G P), ∃ B ∈ a.menu Q,
      good G Q (4*F*Search.tuning n*H.card) B := by
    intro Q m
    obtain ⟨sub,ne⟩ := a.inspected G P m
    obtain ⟨l,u⟩ := h Q m
    exact fourth pos ne (fun _ m => live_path pr (sub m)) l u
  have b : P.card ≤ 2^(2*bits n) := by
    rw [mul_comm,pow_mul]
    exact (show P.card ≤ n^2 by simpa [n,sq] using card_le_univ P).trans
      (Nat.pow_le_pow_left (Nat.lt_pow_succ_log_self (by decide : 1 < 2) n).le _)
  obtain ⟨m,t⟩ := solve_spec s b
  exact ⟨m,t.trans (le_of_eq (by unfold factor n; ring))⟩

variable [Nonempty V]

theorem Policy.reduce {a : Policy V} (pr : Preserves G H P)
    (small : H.card^7 ≤ Fintype.card V^5) (h : a.services G P F) :
    Preserves G (solve G P a.menu) P ∧
    (solve G P a.menu).card ≤ factor (Fintype.card V) F*Search.tuning (Fintype.card V)*H.card := by
  apply Policy.guarantee pr (show 0 < depth (Fintype.card V) from Nat.succ_pos _)
  intro Q m
  obtain ⟨l,u⟩ := h Q m
  exact ⟨flow_case (a.inspected G P m).1 pr l,tree_case pr.1 (tradeoff Fintype.card_pos small).2 u⟩

open scoped Classical in
noncomputable def failures (G P : Graph V) (F : ℕ) (Z : Multiset (Policy V)) :=
  (Z.filter fun a => ¬ a.services G P F).card

omit [Nonempty V] in
theorem pushed (pr : Preserves G H P) (small : H.card^7 ≤ Fintype.card V^5)
    (Z : Multiset (Policy V)) (hn : 0 < Fintype.card V) (F : ℕ) :
    Joint.losses G P (Z.map (fun a => solve G P a.menu))
      (factor (Fintype.card V) F*Search.tuning (Fintype.card V)*H.card) ≤ failures G P F Z := by
  classical
  have := Fintype.card_pos_iff.mp hn
  rw [Joint.losses,Multiset.filter_map,Multiset.card_map,failures]
  apply Multiset.card_le_card
  apply Multiset.monotone_filter_right
  intro a bad h
  exact bad (Policy.reduce pr small h)

theorem bridge {C b : ℕ} (opt : SteinerOptimal G P H) (c : ℕ) (hb : 0 < b)
    (growth : factor (Fintype.card V) F ^ b ≤ C * Fintype.card V)
    (Z : Multiset (Policy V)) (pos : 0 < Z.card)
    (svc : H.card^7 < Fintype.card V^5 →
      Fintype.card V^c * failures G P F Z ≤ Z.card) :
    let n := Fintype.card V
    let Y := Joint.law G P c (Z.map (fun a => solve G P a.menu))
    0 < Y.card ∧ (∀ J ∈ Y, Preserves G J P) ∧
    n^c * (Y.filter fun J =>
      coefficient b (Joint.excess C b c) * n^(4*b+7) * H.card^(7*b) < J.card^(7*b)).card ≤ Y.card := by
  refine Joint.ratio hb growth opt c _ (by simpa) ?_
  intro small
  rw [Multiset.card_map]
  exact (Nat.mul_le_mul_left _ (pushed opt.1 small.le Z Fintype.card_pos F)).trans (svc small)
end ReachabilityPreservers.Density
