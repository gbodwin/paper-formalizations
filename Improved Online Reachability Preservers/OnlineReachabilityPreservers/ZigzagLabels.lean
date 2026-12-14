import OnlineReachabilityPreservers.ZigzagReturn

/-! A cut on each of the first two labels makes the start and the
terminal label determine a whole record. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.DescendingReturn
open Finset Detour OrderedExpansion HalfCrossing BlockSample
local notation "Before" => SourceAudit.BeforeIn
variable {n p h : ℕ} {rows : Fin p → List (Fin n)}
  {T : Type} [Fintype T]

omit [Fintype T] in
private theorem cut (U : Finset T) (pos : 0 < h)
    (key : T → Fin p) (bad : T → List (Fin p))
    (off : ∀ q, key q ∉ bad q) (size : ∀ q, (bad q).length ≤ h) :
    ∃ V ⊆ U, U.card ≤ 4*h*V.card ∧ ∀ q ∈ V, ∀ r ∈ V, key q ∉ bad r := by
  classical
  let C := Fin p → Fin (2*h)
  let _ : NeZero (2*h) := ⟨by omega⟩
  let P (f : C) := U.filter fun q => survives (show 0 < 2*h by omega) (key q) (bad q).toFinset f
  have fee : 2*(∑ q ∈ U, (bad q).toFinset.card) ≤ 2*h*U.card := by
    rw [mul_assoc, mul_comm h]
    exact Nat.mul_le_mul_left _ ((sum_le_sum (g := fun _ => h)
      (fun q _ => (List.toFinset_card_le _).trans (size q))).trans_eq (by simp))
  have keep : ∃ f, U.card ≤ 4*h*(P f).card := by
    by_contra! low
    have lt := sum_lt_sum_of_nonempty (univ_nonempty (α := C)) (fun f _ => low f)
    rw [← mul_sum,sum_const,card_univ,smul_eq_mul,mul_comm (Fintype.card _)] at lt
    have bound := expected_keep (show 0 < 2*h by omega) U key (fun q => (bad q).toFinset)
      (fun q _ m => off q (List.mem_toFinset.mp m)) fee
    rw [← mul_assoc,show 2*2=4 by decide] at bound
    exact lt.not_ge bound
  obtain ⟨f,gain⟩ := keep
  refine ⟨P f,filter_subset ..,gain,?_⟩
  intro q hq r hr mem
  exact (mem_filter.mp hr).2.2 _ (List.mem_toFinset.mpr mem) (mem_filter.mp hq).2.1

/-- K may be a proper subset of all vertex-label pairs. -/
theorem count (ok : HalfBridgeFree (Before rows) (h+4)) (pos : 0 < h)
    (i j a : T → Fin p) (x y z : T → Fin n) (l : T → List (Fin p))
    (data : ∀ q, Record rows h (i q) (j q) (a q) (x q) (y q) (z q) (l q))
    (off : ∀ q, i q ∉ l q)
    (inj : ∀ q r, i q = i r → j q = j r → a q = a r →
      x q = x r → y q = y r → z q = z r → q = r)
    (K : Finset (Fin n × Fin p)) (hit : ∀ q, (x q,a q) ∈ K) :
    Fintype.card T ≤ (4*h)^2*K.card := by
  classical
  obtain ⟨U,_,left,first⟩ := cut univ pos i l off (fun q => (data q).size)
  obtain ⟨V,sub,right,next⟩ := cut U pos j l (fun q => (data q).clear) (fun q => (data q).size)
  have bad (q) (hq : q ∈ V) (r) (hr : r ∈ V) (eq : x q = x r) (last : a q = a r)
      (diff : j q ≠ j r) (ord : (z q = z r ∧ j q < j r) ∨ Before rows (a q) (z q) (z r)) :
      False := by
    have t := data r
    rw [← eq,← last] at t
    exact conflict ok (data q) t diff (first q (sub hq) r (sub hr)) (next q hq r hr) ord
  have small : V.card ≤ K.card := by
    apply card_le_card_of_injOn (fun q => (x q,a q)) (fun q _ => hit q)
    intro q hq r hr eq
    obtain ⟨e,f⟩ := Prod.mk.inj eq
    have t := data r
    rw [← e,← f] at t
    by_cases mid : j q = j r
    · rw [← mid] at t
      obtain ⟨u,v,w⟩ := same ok (data q) t
      exact inj q r u mid f e v w
    by_cases endEq : z q = z r
    · rcases lt_or_gt_of_ne mid with lt|lt
      · exact (bad q hq r hr e f mid (.inl ⟨endEq,lt⟩)).elim
      exact (bad r hr q hq e.symm f.symm (Ne.symm mid) (.inl ⟨endEq.symm,lt⟩)).elim
    rcases listBefore_total (paths := rows) (data q).on t.on endEq with step|step
    · exact (bad q hq r hr e f mid (.inr step)).elim
    rw [f] at step
    exact (bad r hr q hq e.symm f.symm (Ne.symm mid) (.inr step)).elim
  rw [sq,mul_assoc,← card_univ]
  exact left.trans (Nat.mul_le_mul_left _ (right.trans (Nat.mul_le_mul_left _ small)))

end OnlineReachabilityPreservers.DescendingReturn
