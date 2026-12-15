import OnlineReachabilityPreservers.MapleCover

/-! Independence after compression. The penalty for saturated incidences is paid only once. -/

set_option autoImplicit false
namespace OnlineReachabilityPreservers.Maple
open Finset Birch Larch
local notation "Before" => SourceAudit.BeforeIn
variable {V : Type*} [DecidableEq V] {U : Finset V} {F P : Finset (Finset V)}
variable {tags : Finset V → Finset (Finset V)} {q d b m D C : ℕ}

theorem survive (inside : ∀ e ∈ F, e ⊆ U) (rule : Rules F tags q b C)
    (sub : P ⊆ F) (maxed : ∀ e ∈ F, e ∉ P → Blocked tags P D C e)
    (cheap : P.card*b ≤ d*U.card) :
    ∃ S ⊆ U, (∀ e ∈ F, ¬ e ⊆ S) ∧
      (U.card:ℝ)*rate q d ≤ S.card + ((hot P U D).card:ℝ) := by
  obtain ⟨G,inG,cost,hit⟩ := cover inside rule sub maxed
  have part (s) (m : s ∈ G) := (inG s m).1
  obtain ⟨A,subA,big,okay⟩ := independent part
    (fun s m => card_pos.mp ((Nat.zero_le q).trans_lt (inG s m).2))
  have base := average (q := q) part (fun s m => Nat.le_sub_one_of_lt (inG s m).2) (cost.trans cheap)
  refine ⟨A \ hot P U D,sdiff_subset.trans subA,?_,(base.trans big).trans ?_⟩
  · intro e me inc
    rcases hit e me with ⟨x,on,off⟩|⟨s,m,sube⟩
    · exact (mem_sdiff.mp (inc on)).2 off
    exact okay s m (sube.trans (inc.trans sdiff_subset))
  have le : A.card ≤ (A \ hot P U D).card + (hot P U D).card :=
    Nat.sub_le_iff_le_add.mp (le_card_sdiff ..)
  exact_mod_cast le

theorem select (inside : ∀ e ∈ F, e ⊆ U) (rule : Rules F tags q b C)
    (mass : 49*m ≤ 60*U.card) (enough : 61 ≤ 96*rate q d) (pos : 0 < d)
    (small : ∀ P ⊆ F, Fits tags P (96*d) C → P.card*b ≤ d*U.card) :
    ∃ S ⊆ U, 61*m ≤ 120*S.card ∧ ∀ e ∈ F, ¬ e ⊆ S := by
  obtain ⟨P,sub,cap,maxed⟩ := maximal tags F (96*d) C
  have low := small P sub cap
  obtain ⟨S,part,ok,amount⟩ := survive inside rule sub maxed low
  have spent := (heat (D := 96*d) (fun e h => inside e (sub h))
    (fun e h => (rule.size e (sub h)).2)).trans low
  have trim : 96*(hot P U (96*d)).card ≤ U.card := by
    apply Nat.le_of_mul_le_mul_left _ pos
    simpa only [mul_comm,mul_left_comm,mul_assoc] using spent
  refine ⟨S,part,?_,ok⟩
  have goal : 61*(m:ℝ) ≤ 120*S.card := by
    have h : 49*(m:ℝ) ≤ 60*U.card := by exact_mod_cast mass
    have t : 96*((hot P U (96*d)).card:ℝ) ≤ U.card := by exact_mod_cast trim
    linarith only [t,h,amount,mul_le_mul_of_nonneg_left enough (Nat.cast_nonneg (α := ℝ) U.card),
      Nat.cast_nonneg (α := ℝ) m]
  exact_mod_cast goal

end OnlineReachabilityPreservers.Maple
