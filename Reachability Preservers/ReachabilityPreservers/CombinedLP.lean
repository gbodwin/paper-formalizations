import ReachabilityPreservers.AdaptiveLP

namespace ReachabilityPreservers.Rounding
open Finset Density
open scoped Classical

variable {V : Type*} [LinearOrder V] [Fintype V] [Nonempty V]
  {G Q H P : Graph V} {c F : ℕ}

abbrev Tables (V : Type*) := Graph V → LP V
abbrev Trees (V : Type*) := Graph V → Multiset (V → Graph V)

def Optimizer (G P : Graph V) (X : Tables V) :=
  ∀ Q ⊆ Density.active G P, Q.Nonempty →
    (∃ y : LP V, y.Feasible G Q (depth (Fintype.card V))) →
    (X Q).Optimal G Q (depth (Fintype.card V))

def Junctions (G P : Graph V) (T : Trees V) (c F : ℕ) :=
  (∀ Q, 0 < (T Q).card) ∧
  ∀ Q ⊆ Density.active G P, Q.Nonempty →
    Fintype.card V^(c+3)*losses (rooted G Q F) (T Q) ≤ (T Q).card

def offers (G : Graph V) (X : Tables V) (T : Trees V) (c : ℕ) (Q : Graph V) :=
  let n := Fintype.card V
  let S := law G Q (X Q) (depth n) (Search.tuning n) (c+3)
  S.bind fun B => (T Q).map fun J => best G Q (options B J)

variable {X : Tables V} {T : Trees V}

theorem offered (G Q : Graph V) (X : Tables V) (T : Trees V) (c : ℕ) :
    let n := Fintype.card V
    (offers G X T c Q).card =
      (law G Q (X Q) (depth n) (Search.tuning n) (c+3)).card*(T Q).card :=
  volume _ _ _ (by intro B; rw [Multiset.card_map])

omit [Nonempty V] in
theorem loosen {k d u : ℕ} {B : Graph V} (h : cheap G H Q d k u B) (l : u ≤ F) :
    cheap G H Q d k F B := by
  intro z
  obtain ⟨a,b,t⟩ := h z
  exact ⟨a,b,t.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ l))⟩

theorem short_service (lp : Optimizer G P X) (pr : Preserves G H P)
    (sub : Q ⊆ Density.active G P) (ne : Q.Nonempty)
    (ge : rate (Fintype.card V) (c+3) ≤ F) :
    let n := Fintype.card V
    let S := law G Q (X Q) (depth n) (Search.tuning n) (c+3)
    n^(c+3)*losses (cheap G H Q (depth n) (Search.tuning n) F) S ≤ S.card := by
  let n := Fintype.card V
  let D := depth n
  let k := Search.tuning n
  let S := law G Q (X Q) D k (c+3)
  by_cases feas : ∃ y : LP V, y.Feasible G Q D
  · have opt := lp Q sub ne feas
    have hn : 0 < n := Fintype.card_pos
    have scale := (tradeoff (o := 0) hn (by simp)).1
    have a := (guarantee opt.1 ne (Search.tune hn).1 scale (c+3)).2
    apply le_trans _ a
    apply Nat.mul_le_mul_left
    apply Multiset.card_le_card
    apply Multiset.monotone_filter_right
    intro B bad h
    exact bad (loosen (compare pr sub opt h) ge)
  · have y : losses (cheap G H Q D k F) S = 0 := by
      apply Multiset.card_eq_zero.mpr
      apply Multiset.filter_eq_nil.mpr
      intro B _ bad
      apply bad
      intro h
      obtain ⟨w,m,_⟩ := Rounding.integral pr.1 h
      exact (feas ⟨w,m⟩).elim
    change n^(c+3)*losses (cheap G H Q D k F) S ≤ S.card
    rw [y,mul_zero]
    exact Nat.zero_le _

theorem local_service (hn : 2 ≤ Fintype.card V)
    (lp : Optimizer G P X) (rt : Junctions G P T c F)
    (pr : Preserves G H P) (small : H.card^7 < Fintype.card V^5)
    (ge : rate (Fintype.card V) (c+3) ≤ F) :
    service G P (4*F*Search.tuning (Fintype.card V)*H.card)
      (Fintype.card V^(c+2)) (offers G X T c) := by
  let n := Fintype.card V
  let k := Search.tuning n
  let D := depth n
  let w := 4*F*k*H.card
  intro Q sub ne
  let S := law G Q (X Q) D k (c+3)
  let R := T Q
  let out := fun B => R.map fun J => best G Q (options B J)
  have short := short_service lp pr sub ne ge
  have len (B) : (out B).card = R.card := Multiset.card_map _ _
  have yes (B) (s : cheap G H Q D k F B) :
      n^(c+3)*losses (good G Q w) (out B) ≤ 1*R.card := by
    rw [one_mul]
    apply le_trans _ (rt.2 Q sub ne)
    apply Nat.mul_le_mul_left
    apply push (p := rooted G Q F) (q := good G Q w) (fun J => best G Q (options B J)) R
    intro J j
    have long := tree_case pr.1 (tradeoff Fintype.card_pos small.le).2 j
    exact Density.winner (fourth (Nat.succ_pos _) ne (fun _ m => live_path pr (sub m)) s long)
  have m := mix S out (cheap G H Q D k F) (good G Q w) R.card 1 (n^(c+3)) len yes
  have t := m.trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ short) _)
  change n^(c+2)*losses (good G Q w) (S.bind out) ≤ (S.bind out).card
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 2)
  rw [volume S out R.card len]
  calc
    _ ≤ n*(n^(c+2)*losses (good G Q w) (S.bind out)) := Nat.mul_le_mul_right _ hn
    _ = n^(c+3)*losses (good G Q w) (S.bind out) := by rw [pow_succ' n (c+2),mul_assoc]
    _ ≤ _ := t
    _ = _ := by rw [one_mul,two_mul]

def smallLaw (G P : Graph V) (X : Tables V) (T : Trees V) (c : ℕ) :=
  run (offers G X T c) P.card (Density.active G P)

theorem positive (rt : Junctions G P T c F) (X : Tables V) :
    0 < (smallLaw G P X T c).card := by
  rw [smallLaw,size]
  apply pow_pos
  apply common_pos
  intro Q
  rw [offered,law,Multiset.card_map]
  exact Nat.mul_pos (resources G (X Q) _ _).1 (rt.1 Q)

theorem small_bound (hn : 2 ≤ Fintype.card V)
    (lp : Optimizer G P X) (rt : Junctions G P T c F)
    (pr : Preserves G H P) (small : H.card^7 < Fintype.card V^5)
    (ge : rate (Fintype.card V) (c+3) ≤ F) :
    let n := Fintype.card V
    let Z := smallLaw G P X T c
    n^c*Joint.losses G P Z (factor n F*Search.tuning n*H.card) ≤ Z.card := by
  let n := Fintype.card V
  have b : P.card ≤ 2^(2*bits n) := by
    rw [mul_comm,pow_mul]
    exact (Thin.cap P).trans (Nat.pow_le_pow_left
      (Nat.lt_pow_succ_log_self (by decide : 1 < 2) n).le _)
  have t := final_bound (local_service hn lp rt pr small ge) b
  have h : 0 < n := Fintype.card_pos
  apply Nat.le_of_mul_le_mul_left _ (pow_pos h 2)
  dsimp only [smallLaw,factor]
  rw [← mul_assoc,mul_comm (n^2),← pow_add]
  have eq : 8*F*(2*bits n+1)*Search.tuning n*H.card =
      2*(4*F*Search.tuning n*H.card)*(2*bits n+1) := by ring
  rw [eq]
  exact t.trans (Nat.mul_le_mul_right _ (Thin.cap P))

theorem ratio {b A : ℕ} (hn : 2 ≤ Fintype.card V)
    (lp : Optimizer G P X) (rt : Junctions G P T c F)
    (opt : SteinerOptimal G P H) (hb : 0 < b)
    (ge : rate (Fintype.card V) (c+3) ≤ F)
    (growth : factor (Fintype.card V) F ^ b ≤ A*Fintype.card V) :
    let n := Fintype.card V
    let Y := Joint.law G P c (smallLaw G P X T c)
    0 < Y.card ∧ (∀ J ∈ Y, Preserves G J P) ∧
    n^c * (Y.filter fun J =>
      coefficient b (Joint.excess A b c) * n^(4*b+7) * H.card^(7*b) < J.card^(7*b)).card ≤ Y.card :=
  Joint.ratio hb growth opt c _ (positive rt X) (fun small => small_bound hn lp rt opt.1 small ge)

end ReachabilityPreservers.Rounding
