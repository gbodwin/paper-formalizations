import OnlineReachabilityPreservers.AssignmentControlSource
import OnlineReachabilityPreservers.AssignmentControlUnique
/-! End-to-end determinism of the raw-word operational semantics. -/
namespace OnlineReachabilityPreservers.AssignmentController
open OfflineNativeDecision (Symbol Word flag token rows Arc rows_length)
open OfflineController (graphWord graph_length rows_eq graph_eq monoClock)
open AssignmentTrial (units fields fields_rows)
open StateTransition Turing Polynomial
variable {n : ℕ}
noncomputable section

theorem outputEq {tm : FinTM2} {i : List (tm.Γ tm.k₀)} {o o' : List (tm.Γ tm.k₁)} {t t' : ℕ}
    (one : TM2OutputsInTime tm i (some o) t) (two : TM2OutputsInTime tm i (some o') t') : o = o' := by
  have same := stop_eq (step := tm.step) (y := haltList tm o) (z := haltList tm o') one two rfl rfl
  simpa [haltList] using congrArg (fun s => s.stk tm.k₁) same

variable {g s d p a b : Word} {t u : ℕ}
def Functional (run : Service) := ∀ ⦃g d p a b t u⦄, run g d p a t → run g d p b u → a = b
def Single (select : Selector) := ∀ ⦃g p d q f f' a b t u⦄,
  select g p d q f a t → select g p d q f' b u → a = b

theorem Directed.unique {select : Selector} (ok : Single select) :
    Functional (Directed select) := by
  intro g d p a b t u one two
  have pre : one.pre = two.pre :=
    congrArg (fun s => s.stk) (stop_eq one.project two.project rfl rfl)
  have list := outputEq one.enumerate two.enumerate
  have plan := one.plan
  rw [pre,list] at plan
  have chosen := ok plan two.plan
  have lift := one.lift
  rw [chosen] at lift
  have post : one.post = two.post :=
    congrArg (fun s => s.stk) (stop_eq lift two.lift rfl rfl)
  have raw : one.raw = two.raw := by
    have inj : Function.Injective OfflineController.pack :=
      fun _ _ eq => Sum.inr.inj (Sum.inr.inj eq)
    apply List.map_injective_iff.mpr inj
    rw [one.combine,two.combine,post]
  have sort := one.normalize
  rw [raw] at sort
  have route := one.route
  rw [outputEq sort two.normalize] at route
  exact outputEq route two.route

theorem pairwiseUnique : Functional (Directed certify) :=
  Directed.unique fun _ _ _ _ _ _ _ _ _ _ a b => (Search.unique a b).2

theorem fixedUnique (s f : Word) : Single (fixed s f) := by
  intro g p d q f₁ f₂ a b t u l r
  exact (Phase.unique l.2.2.2 r.2.2.2).2.2

theorem BudgetRun.unique {n σ p : ℕ} {f f' : Word}
    (l : BudgetRun n σ p f) (r : BudgetRun n σ p f') : f = f' := by
  have step := l.second
  rw [outputEq l.first r.first] at step
  have root := l.sqrt
  rw [outputEq step r.second] at root
  rw [l.out,r.out,outputEq root r.sqrt]

theorem sinkUnique (s : Word) : Functional (sinkService s) := by
  intro g d p a b t u one two
  change Sink _ _ _ _ _ _ at one two
  have targets : one.targets = two.targets :=
    congrArg (fun x => x.stk) (stop_eq one.project two.project rfl rfl)
  have run := one.directed
  rw [targets,one.arith.unique two.arith] at run
  exact Directed.unique (fixedUnique _ _) run two.directed

theorem Start.unique {n x y : ℕ} {targets : Option Word}
    (l : Start n targets x t) (r : Start n targets y u) : x = y := by
  cases l with
  | pairwise _ a =>
    cases r with
    | pairwise _ b => rw [outputEq a b]
  | endpoints _ _ a =>
    cases r with
    | endpoints _ _ b => rw [outputEq a b]

theorem indexedUnique {sink : Service} (ok : Functional sink) (targets : Option Word) :
    Functional (Indexed sink targets) := by
  intro g d p a b t u one two
  have run := one.cover
  rw [one.init.unique two.init] at run
  have same : one.q = two.q := by
    simpa only [NativeIndexQuota.quota,List.length_replicate] using congrArg List.length (outputEq run two.cover)
  have selected := one.assign
  rw [same] at selected
  exact ok selected two.assign

theorem sourceUnique {sink : Service} (ok : Functional sink)
    (l : Source sink g s d p a t) (r : Source sink g s d p b u) : a = b := by
  have selected := l.run
  rw [outputEq l.transpose r.transpose,outputEq l.request r.request] at selected
  have same := ok selected r.run
  have first := l.reverseOrder
  rw [same] at first
  have next := l.reverseEdges
  rw [outputEq first r.reverseOrder] at next
  rw [l.restore,r.restore,same,outputEq next r.reverseEdges]

end
end OnlineReachabilityPreservers.AssignmentController
