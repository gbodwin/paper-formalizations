import OnlineReachabilityPreservers.TerminalNineWindow

/-! Choose a common missing test, then reserve witnesses from the
original input even when the latest entrance used a discarded row. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.TerminalNine
open Finset Detour TerminalCut
local notation "Before" => SourceAudit.BeforeIn
variable {p : ℕ} {V : Type} [LinearOrder V]

theorem reserve_on [Fintype V] (rows pool : Fin p → List V) (ss : ∀ i, (pool i).Nodup) (t : ℕ) :
    ∃ kept : Fin p → List V, (∀ i, (kept i).Sublist (pool i)) ∧
      (∑ i, (pool i).length) ≤ 4*(t+1)*∑ i, (kept i).length ∧ Reserved rows kept t := by
  classical
  have pick (i : Fin p) (v : V) : ∃ b : List (Fin p), i ∉ b ∧ b.length ≤ t+1 ∧
      ∀ R, Possible rows t v i R → ∃ S a, R ≤ S ∧ Entrance rows t v i S a ∧ b = S :: a := by
    let options := univ.filter (Possible rows t v i)
    by_cases ne : options.Nonempty
    · let S := options.max' ne
      obtain ⟨a,ok⟩ := (mem_filter.mp (show S ∈ options from max'_mem options ne)).2
      exact ⟨S :: a,(List.nodup_cons.mp ok.2.1).1,by simpa using ok.1,
        fun R good => ⟨S,a,le_max' options R (mem_filter.mpr ⟨mem_univ _,good⟩),ok,rfl⟩⟩
    exact ⟨[],by simp,by simp,fun R good =>
      (ne ⟨R,mem_filter.mpr ⟨mem_univ _,good⟩⟩).elim⟩
  choose bad off size bound using pick
  obtain ⟨kept,sub,mass,apart⟩ := cut_incidence Prod.fst ss (Nat.succ_pos t)
    (fun a => (bad a.1 a.2).toFinset)
    (fun a hit => off a.1 a.2 (List.mem_toFinset.mp hit))
    (fun a => (List.toFinset_card_le _).trans (size a.1 a.2))
  refine ⟨kept,sub,mass,?_⟩
  intro i v R hit good
  obtain ⟨S,a,le,ok,eq⟩ := bound i v R good
  refine ⟨S,a,le,ok,fun j hj => List.eq_nil_iff_forall_not_mem.mpr fun z hz =>
    apart i v hit j z hz (List.mem_toFinset.mpr ?_)⟩
  rw [eq]
  exact hj


open scoped Classical in
noncomputable def pool (rows : Fin p → List V) (test : Test) (i : Fin p) :=
  (rows i).filter fun v => decide (¬ Event rows i v test)

open scoped Classical in
noncomputable def light (rows : Fin p → List V) (i : Fin p) :=
  (rows i).filter fun v => decide (∃ test, ¬ Event rows i v test)

theorem choose_test (rows : Fin p → List V) :
    ∃ test, (∑ i, (light rows i).length) ≤ 4 * ∑ i, (pool rows test i).length := by
  classical
  let W (test : Test) := ∑ i, (pool rows test i).length
  obtain ⟨t,_,best⟩ := exists_max_image (univ : Finset Test) W ⟨.four,mem_univ _⟩
  have total (l : List V) (i : Fin p) :
      (l.filter fun v => decide (∃ test, ¬ Event rows i v test)).length ≤
        ∑ test : Test, (l.filter fun v => decide (¬ Event rows i v test)).length := by
    induction l with
    | nil => simp
    | cons v l ih =>
      simp only [List.filter_cons]
      by_cases hit : ∃ test, ¬ Event rows i v test
      · rw [ite_eq_left (decide_eq_true hit),List.length_cons]
        obtain ⟨q,no⟩ := hit
        apply Nat.succ_le_of_lt
        refine ih.trans_lt (sum_lt_sum (fun t _ => ?_) ⟨q,mem_univ _,?_⟩)
        · split <;> simp
        · rw [ite_eq_left (decide_eq_true no),List.length_cons]
          omega
      rw [ite_eq_right (by simpa only [decide_eq_true_eq] using hit)]
      exact ih.trans (sum_le_sum fun t _ => by split <;> simp)
  refine ⟨t,?_⟩
  calc
    _ ≤ ∑ i, ∑ test, (pool rows test i).length := sum_le_sum fun i _ => total _ i
    _ = ∑ a, W a := sum_comm
    _ ≤ ∑ _a : Test, W t := sum_le_sum best
    _ = _ := by
      simp only [sum_const,card_univ,smul_eq_mul]
      rw [show Fintype.card Test = 4 by decide]

variable [Fintype V] {rows : Fin p → List V}

theorem prepare (ss : ∀ i, (rows i).Nodup) (free : HalfBridgeFree (Before rows) 9) :
    ∃ (test : Test) (kept : Fin p → List V), (∀ i, (kept i).Sublist (rows i)) ∧
      Missing rows kept test ∧ Reserved rows kept (window test) ∧ NoCycle kept 2 ∧
      (∑ i, (light rows i).length) ≤ 262144 * ∑ i, (kept i).length := by
  classical
  obtain ⟨test,share⟩ := choose_test rows
  have sub (i) : (pool rows test i).Sublist (rows i) := List.filter_sublist
  obtain ⟨part,left,cost,cut⟩ :=
    reserve_on rows (pool rows test) (fun i => (sub i).nodup (ss i)) (window test)
  have before (i) := (left i).trans (sub i)
  have valid := localOrderAdmissible_of_sublist (half := true) ss before free
  obtain ⟨kept,right,pay,safe⟩ := eliminate_half_cycles part
    (fun i => (before i).nodup (ss i)) (by decide : 0 < 2) (fun _ h => valid (by omega))
  refine ⟨test,kept,fun i => (right i).trans (before i),?_,?_,safe,?_⟩
  · intro i v on
    exact of_decide_eq_true (List.mem_filter.mp ((left i).subset ((right i).subset on))).2
  · intro i v R on poss
    obtain ⟨S,a,lt,e,off⟩ := cut ((right i).subset on) poss
    refine ⟨S,a,lt,e,fun j hit => ?_⟩
    exact List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero
      ((right j).length_le.trans (by rw [off j hit]; rfl)))
  · have w : 4 * (window test + 1) ≤ 16 := by cases test <;> decide
    have bound := cost.trans (Nat.mul_le_mul_right _ w)
    norm_num at pay
    omega

end OnlineReachabilityPreservers.TerminalNine
