import OnlineReachabilityPreservers.TangleErase
import OnlineReachabilityPreservers.RaffleSplit

/-! Extract the labelled comparisons of a short walk in the pieces. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Tangle
open Finset Raffle
local notation "Before" => SourceAudit.BeforeIn
variable {V I Ω T : Type*} [DecidableEq V]
  {q : I → ℕ} {c : ∀ i, Ω → Fin (q i)} {rows : I → List V}

inductive Walk (rows : I → List V) : V → V → List (Step I V) → Prop where
  | nil (a : V) : Walk rows a a []
  | cons {x y z : V} {i : I} {es : List (Step I V)} :
      Before rows i x y → Walk rows y z es → Walk rows x z ((i,x,y)::es)

def Shows (i : I) (x : V) (es : List (Step I V)) :=
  ∃ e ∈ es, e.1 = i ∧ (e.2.1 = x ∨ e.2.2 = x)

def Match (c : ∀ i, Ω → Fin (q i)) (f : V → Ω) (e : Step I V) :=
  c e.1 (f e.2.1) = c e.1 (f e.2.2)

omit [DecidableEq V] in
theorem realize {f : V → Ω} {es : List (Step I V)} (hit : ∀ e ∈ es, Match c f e) :
    event c es f = 1 := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    obtain ⟨i,x,y⟩ := e
    have eq : c i (f x) = c i (f y) := hit (i,x,y) List.mem_cons_self
    simp only [event,eq,ite_true]
    exact
      (ih fun e h => hit e (List.mem_cons_of_mem _ h))

theorem trace {G : Arcs V} {a b : V} {d : ℕ} {f : V → Ω} {Z : I → Finset V}
    (edgewise : ∀ ⦃s t⦄, Edge G s t →
      ∃ i, Before rows i s t ∧ s ∈ Z i ∧ t ∈ Z i ∧ c i (f s) = c i (f t))
    (back : b ∈ reachIn G a d) :
    ∃ es, Walk rows b a es ∧ es.length ≤ d ∧ (∀ e ∈ es, Match c f e) ∧
      ∀ e ∈ es, e.2.1 ∈ Z e.1 ∧ e.2.2 ∈ Z e.1 := by
  induction d generalizing b with
  | zero =>
    obtain rfl := mem_singleton.mp back
    exact ⟨[],.nil _,by simp⟩
  | succ d ih =>
    rcases reachIn_succ.mp back with p | ⟨t,e,tail⟩
    · obtain ⟨es,w,l,h,z⟩ := ih p
      exact ⟨es,w,l.trans (by omega),h,z⟩
    obtain ⟨i,st,sb,tt,same⟩ := edgewise e
    obtain ⟨es,w,l,h,z⟩ := ih tail
    refine ⟨_,.cons st w,Nat.succ_le_succ l,?_,?_⟩
    · intro a m
      rcases List.mem_cons.mp m with rfl|m
      · exact same
      · exact h a m
    intro a m
    rcases List.mem_cons.mp m with rfl|m
    · exact ⟨sb,tt⟩
    · exact z a m

end OnlineReachabilityPreservers.Tangle
