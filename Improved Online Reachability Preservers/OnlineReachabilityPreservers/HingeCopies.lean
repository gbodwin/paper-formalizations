import OnlineReachabilityPreservers.HingeLayer

/-! Keep only incidences selected on both sides. The two splittings use
different seeds, each attached to an original node on the opposite side. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Hinge
open Finset Raffle Tangle
open scoped Sigma.Lex
local notation "Before" => SourceAudit.BeforeIn
variable {I V Ω Λ : Type*} [LinearOrder I] [DecidableEq V]
  {q : V → ℕ} {r : I → ℕ} (rows : I → List V)
  (Z : V → Finset I) (c : ∀ v, Ω → Fin (q v)) (f : I → Ω)
  (Y : I → Finset V) (b : ∀ i, Λ → Fin (r i)) (g : V → Λ)

def trim (i : I) := (rows i).filter fun v => decide (i ∈ Z v)
def tag (i : I) (v : V) : Σ w, Fin (q w) := ⟨v,c v (f i)⟩
def copies (i : I) := (trim rows Z i).map (tag c f i)
def joint (s : Σₗ i, Fin (r i)) :=
  (pieces (trim rows Z) Y b g s).map (tag c f s.fst)

omit [DecidableEq V] in
theorem source (i : I) : ((copies rows Z c f i).map Sigma.fst).Sublist (rows i) := by
  simpa [copies,List.map_map,Function.comp_def,tag] using
    (show (trim rows Z i).Sublist (rows i) from List.filter_sublist)

theorem to_source (ss : ∀ i, (rows i).Nodup) {i u v}
    (step : Before (copies rows Z c f) i u v) : Before rows i u.1 v.1 :=
  listBefore_of_sublist (ss i) (source rows Z c f i)
    (listBefore_map Sigma.fst ((source rows Z c f i).nodup (ss i)) step)

omit [DecidableEq V] in
theorem copy_mem {i u} (m : u ∈ copies rows Z c f i) :
    i ∈ Z u.1 ∧ u.2 = c u.1 (f i) := by
  obtain ⟨w,hw,rfl⟩ := List.mem_map.mp m
  exact ⟨of_decide_eq_true (List.mem_filter.mp hw).2,rfl⟩

omit [DecidableEq V] in
theorem copy_simple (ss : ∀ i, (rows i).Nodup) (i : I) : (copies rows Z c f i).Nodup :=
  List.Nodup.of_map Sigma.fst ((source rows Z c f i).nodup (ss i))

theorem under (s : Σₗ i, Fin (r i)) :
    (joint rows Z c f Y b g s).Sublist (copies rows Z c f s.fst) :=
  List.filter_sublist.map _

theorem joint_mem {s u} (m : u ∈ joint rows Z c f Y b g s) :
    u.1 ∈ Y s.fst ∧ b s.fst (g u.1) = s.snd := by
  obtain ⟨w,hw,rfl⟩ := List.mem_map.mp m
  exact Raffle.mem Y g hw

end OnlineReachabilityPreservers.Hinge
