import OnlineReachabilityPreservers.DappleSplit
import OnlineReachabilityPreservers.DappleChoice

/-! A witness is charged only if two of its required labels survive. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Dapple
open Finset Raffle Tangle
local notation "Before" => SourceAudit.BeforeIn
variable {I V T : Type*} [DecidableEq V] [Fintype T] {D k : ℕ}
  {rows : I → List V} {R : I → I → Prop} {F : T → List (Step I V)}
  {j l : T → I} {x : T → V}

def Two (rows : I → List V) (k : ℕ) (R : I → I → Prop)
    (F : T → List (Step I V)) (j l : T → I) (x : T → V) :=
  ∀ ⦃i a b es⦄, Before rows i a b → Tangle.Walk rows b a es → Forest es → es.length ≤ k-3 →
    (∀ e ∈ es, R i e.1) ∨ ∃ t, (∀ e ∈ F t, e ∈ es) ∧ Shows (j t) (x t) ((i,a,b)::es) ∧
      ∃ e ∈ (i,a,b)::es, e.1 = l t

def keep (rows : I → List V) (g : I → Fin D) (b : Fin D) (i : I) :=
  if g i = b then rows i else []

variable (g : I → Fin D) (b : Fin D)

omit [DecidableEq V] in
theorem sub (rows : I → List V) (i : I) : (keep rows g b i).Sublist (rows i) := by
  unfold keep
  split <;> simp

theorem used {i u v} (h : Before (keep rows g b) i u v) : g i = b := by
  by_contra away
  have m := h.1
  simp [keep,away] at m

theorem lift (ss : ∀ i, (rows i).Nodup) {u v es} (w : Tangle.Walk (keep rows g b) u v es) :
    Tangle.Walk rows u v es ∧ ∀ e ∈ es, g e.1 = b := by
  induction w with
  | nil => exact ⟨.nil _,by simp⟩
  | @cons u v z i es step w ih =>
    refine ⟨.cons (listBefore_of_sublist (ss i) (sub g b rows i) step) ih.1,?_⟩
    intro e m
    rcases List.mem_cons.mp m with rfl|m
    · exact used g b step
    exact ih.2 e m

theorem restrict (ss : ∀ i, (rows i).Nodup) (h : Two rows k R F j l x) :
    Cover (keep rows g b) k R (fun t : cells j l g b => F t) (fun t => j t) (fun t => x t) := by
  intro i u v es uv w simple len
  obtain ⟨old,live⟩ := lift g b ss w
  rcases h (listBefore_of_sublist (ss i) (sub g b rows i) uv) old simple len with ok|⟨t,m,s,e,on,eq⟩
  · exact .inl ok
  have all : ∀ e ∈ (i,u,v)::es, g e.1 = b := by
    intro a ha
    rcases List.mem_cons.mp ha with rfl|ha
    · exact used g b uv
    exact live a ha
  have ht : t ∈ cells j l g b := by
    obtain ⟨r,hr,er,_⟩ := s
    exact mem_filter.mpr ⟨mem_univ _,er ▸ all r hr,eq ▸ all e on⟩
  exact .inr ⟨⟨t,ht⟩,m,s⟩

end OnlineReachabilityPreservers.Dapple
