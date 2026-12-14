import OnlineReachabilityPreservers.RaffleErase
import OnlineReachabilityPreservers.CascadeResidual

/-! Check only the unmarked steps that can actually occur on short returns. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Raffle
open Finset SharedBins
open scoped Sigma.Lex
local notation "Before" => SourceAudit.BeforeIn
variable {V I Ω T : Type*} [DecidableEq V] [Fintype V] [Fintype I]
  {q u : I → ℕ} {c : ∀ i, Ω → Fin (q i)} {rows : I → List V}
  {j : T → I} {x y : T → V} {k : ℕ}


def Allowed (rows : I → List V) (j : T → I) (x y : T → V) (i : I) (a b : V) :=
  Before rows i a b ∧ ¬ ∃ t, j t = i ∧ x t = a ∧ y t = b

open scoped Classical
noncomputable def graph (rows : I → List V) (j : T → I) (x y : T → V) : Arcs V :=
  univ.filter fun e => ∃ i, Allowed rows j x y i e.1 e.2

theorem edge {i : I} {a b : V} (e : Allowed rows j x y i a b) :
    Edge (graph rows j x y) a b :=
  mem_filter.mpr ⟨mem_univ _,i,e⟩

def Contact (rows : I → List V) (j : T → I) (x y : T → V) (k : ℕ) (i l : I) :=
  ∃ a b s t d h, Before rows i a b ∧ b ∈ reachIn (graph rows j x y) s d ∧
    Allowed rows j x y l s t ∧ t ∈ reachIn (graph rows j x y) a h ∧ d+1+h ≤ k-3

def Compatible (rows : I → List V) (j : T → I) (x y : T → V) (k : ℕ)
    (c : ∀ i, Ω → Fin (q i)) :=
  ∀ ⦃i l⦄, Contact rows j x y k i l → ∀ z w, c l z = c l w → c i z = c i w

omit [Fintype V] in
theorem extend {G : Arcs V} {a b s : V} {d : ℕ}
    (prev : a ∈ reachIn G b d) (step : Edge G b s) : a ∈ reachIn G s (d+1) := by
  induction d generalizing a with
  | zero =>
    obtain rfl := mem_singleton.mp prev
    exact reachIn_succ.mpr (.inr ⟨s,step,target_mem_reachIn ..⟩)
  | succ d ih =>
    rcases reachIn_succ.mp prev with p|⟨v,e,p⟩
    · exact reachIn_succ.mpr (.inl (ih p))
    exact reachIn_succ.mpr (.inr ⟨v,e,ih p⟩)

theorem propagate (ok : Compatible rows j x y k c) (f : V → Ω)
    {G : Arcs V}
    (step : ∀ ⦃s t⦄, Edge G s t → ∃ l, Allowed rows j x y l s t ∧ c l (f s) = c l (f t))
    {i a b} (ab : Before rows i a b) {d h : ℕ} {s : V}
    (pre : b ∈ reachIn (graph rows j x y) s d) (post : s ∈ reachIn G a h)
    (len : d+h ≤ k-3) : c i (f s) = c i (f a) := by
  induction h generalizing d s with
  | zero => rw [show s = a from mem_singleton.mp post]
  | succ h ih =>
    rcases reachIn_succ.mp post with earlier|⟨t,e,tail⟩
    · exact ih pre earlier (by omega)
    obtain ⟨l,st,same⟩ := step e
    have later : t ∈ reachIn (graph rows j x y) a h :=
      project_reachIn id (fun {_ _} h => edge (step h).choose_spec.1) h tail
    have touch : Contact rows j x y k i l := ⟨a,b,s,t,d,h,ab,pre,st,later,by omega⟩
    exact (ok touch _ _ same).trans (ih (extend pre (edge st)) tail (by omega))

end OnlineReachabilityPreservers.Raffle
