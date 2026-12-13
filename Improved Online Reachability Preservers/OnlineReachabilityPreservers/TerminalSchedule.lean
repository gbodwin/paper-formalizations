import OnlineReachabilityPreservers.TerminalSequence
import OnlineReachabilityPreservers.RankScheduleSelect
import OnlineReachabilityPreservers.WindowPairScore

/-! Reserve all even entrance lengths with one restriction on row labels. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.TerminalSequence
open Detour Finset TerminalCut
local notation "Before" => SourceAudit.BeforeIn
variable {p K t t' : ℕ} {V : Type} [LinearOrder V] {rows kept : Fin p → List V}

def depth (h : ℕ) := (h-1)/2
def tested (h t : ℕ) := ∃ j ≤ depth h, t = 2*(j+1)
def fee (h : ℕ) := (depth h + 1) * (2*(depth h + 1) + 1)

theorem covers (h j : ℕ) (pos : 0 < j) (fit : j+4 ≤ h+4) :
    ∃ t, tested h t ∧ j ≤ t ∧ t ≤ j+1 := by
  refine ⟨2*((j-1)/2+1),⟨(j-1)/2,?_,rfl⟩,by omega,by omega⟩
  unfold depth
  omega

theorem reserve [Fintype V] (h : ℕ) (ss : ∀ i, (rows i).Nodup) :
    ∃ part : Fin p → List V, (∀ i, (part i).Sublist (rows i)) ∧
      (∑ i, (rows i).length) ≤ 4*fee h*∑ i, (part i).length ∧
      ∀ t, tested h t → Reserved rows part t := by
  classical
  have pick (t : ℕ) (i : Fin p) (v : V) : ∃ b : List (Fin p), i ∉ b ∧ b.length ≤ t+1 ∧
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
  let B (i : Fin p) (v : V) :=
    (range (depth h + 1)).biUnion fun j => (bad (2*(j+1)) i v).toFinset
  have miss (i v) : i ∉ B i v := by simp [B,off]
  have small (i v) : (B i v).card ≤ fee h := by
    refine card_biUnion_le.trans ?_
    calc
      _ ≤ ∑ _j ∈ range (depth h+1), (2*(depth h+1)+1) := by
        refine sum_le_sum fun j hj => (List.toFinset_card_le _).trans ((size _ i v).trans ?_)
        have := mem_range.mp hj
        omega
      _ = fee h := by rw [sum_const,card_range,smul_eq_mul]; rfl
  obtain ⟨part,sub,mass,apart⟩ := cut_incidence Prod.fst ss (by unfold fee; positivity : 0 < fee h)
    (fun a => B a.1 a.2) (fun a => miss _ _) (fun a => small _ _)
  refine ⟨part,sub,mass,?_⟩
  rintro _ ⟨k,le,rfl⟩ i v R hit possible
  obtain ⟨S,a,low,entry,eq⟩ := bound _ i v R possible
  refine ⟨S,a,low,entry,fun j hj => List.eq_nil_iff_forall_not_mem.mpr (fun z hz => ?_)⟩
  apply apart i v hit j z hz
  rw [← eq] at hj
  exact mem_biUnion.mpr ⟨k,mem_range.mpr (by omega),List.mem_toFinset.mpr hj⟩

end OnlineReachabilityPreservers.TerminalSequence
