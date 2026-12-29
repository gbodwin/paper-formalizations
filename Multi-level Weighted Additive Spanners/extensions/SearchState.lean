import GridLimit
namespace MLWAS.FirstSet
open Finset Repair
open scoped Classical
noncomputable section
variable {V : Type} [Fintype V] {G : Graph V} {S : Finset V}

structure State (G : Graph V) (S : Finset V) where
  live : active G S ≠ ∅
  g : ℕ
  pos : 0 < g
  le : g ≤ G.E.card
  lost : ∀ i, 0 < i → i < g → Lost G S (root V) i
  t : ℕ
  lt : t < Repair.cap G g
  w : Weights V
  trace : Repair.Trace G S (root V) g t w

def start (live : active G S ≠ ∅) : State G S :=
  ⟨live,1,one_pos,nontrivial_cost live (input_ok G S),
   fun _ a b => by omega,0,by unfold Repair.cap; omega,_,.start⟩

variable (s : State G S)
def remaining (s : State G S) :=
  (G.E.card-s.g)*Repair.cap G G.E.card + (Repair.cap G s.g - s.t)

theorem positive : 0 < remaining s := by
  have := s.lt
  unfold remaining
  omega

theorem initial (live : active G S ≠ ∅) :
    remaining (start live) ≤ G.E.card * Repair.cap G G.E.card := by
  have m := nontrivial_cost live (input_ok G S)
  change (G.E.card-1)*Repair.cap G G.E.card+(Repair.cap G 1-0) ≤ _
  conv => rhs; lhs; rw [show G.E.card = G.E.card-1+1 by omega]
  rw [add_mul,one_mul,Nat.sub_zero]
  apply Nat.add_le_add_left
  unfold Repair.cap
  gcongr
  exact m

theorem mass_pos : 0 < mass G s.w :=
  update_mass (updates_of_trace s.trace) (nontrivial_cost s.live (input_ok G S))

abbrev Ticket (s : State G S) := Draw G s.w s.g
abbrev Answer (G : Graph V) (S : Finset V) := {H : Edges V // Result G (root V) S H}
abbrev Step (G : Graph V) (S : Finset V) := Answer G S ⊕ State G S
def sample (u : Ticket s) := imageOf (pick G s.w) u
def candidate (u : Ticket s) := trial G (root V) S (4*s.g) (pick G s.w) u

theorem support (u : Ticket s) : candidate s u ⊆ G.E :=
  finish_sub (sample_sub (fun i => (ticket G s.w i).1.property) u)

def advance {w' : Weights V} (tr : Repair.Trace G S (root V) s.g (s.t+1) w') :
    {v : State G S // remaining v < remaining s} := by
  have t := s.lt
  by_cases l : s.t + 1 < Repair.cap G s.g
  · refine ⟨⟨s.live,s.g,s.pos,s.le,s.lost,s.t+1,l,w',tr⟩,?_⟩
    simp only [remaining]
    omega
  have z : Lost G S (root V) s.g := ⟨w',by rwa [← show s.t+1 = Repair.cap G s.g by omega]⟩
  have m := nontrivial_cost s.live (input_ok G S)
  have g := loss_bound m z (input_ok G S)
  have prev : ∀ i, 0 < i → i < s.g + 1 → Lost G S (root V) i := by
    intro i p h
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h) with hi | rfl
    · exact s.lost i p hi
    · exact z
  refine ⟨⟨s.live,s.g+1,Nat.succ_pos _,g,prev,0,by unfold Repair.cap; omega,_,.start⟩,?_⟩
  have h : Repair.cap G (s.g+1) ≤ Repair.cap G G.E.card := by
    have : s.g+1 ≤ G.E.card := g
    unfold Repair.cap
    gcongr
  simp only [remaining,Nat.sub_zero]
  rw [show G.E.card - s.g = G.E.card - (s.g+1)+1 by omega,add_mul,one_mul]
  omega

def transition (u : Ticket s) :
    {v : Step G S // ∀ t, v = Sum.inr t →
      remaining t < remaining s ∨ (t = s ∧ u ∈ rejected G S s.w s.g)} := by
  by_cases ok : Spans G (candidate s u) (2*G.W) S
  · exact ⟨.inl ⟨_,Or.inr ⟨s.live,s.g,s.pos,s.lost,s.t,s.lt,s.w,s.trace,u,rfl,ok⟩⟩,by simp⟩
  let bad := missed_pair (support s u) ok
  let D := bad.choose
  have f : D.x ∈ S ∧ D.y ∈ S ∧ Miss (candidate s u) D := bad.choose_spec
  by_cases low : LowCost s.w s.g (sample s u) D
  · let v := advance s (.step s.trace s.lt u f.1 f.2.1 f.2.2 low)
    exact ⟨.inr v.val,fun t e => Or.inl ((Sum.inr.inj e) ▸ v.property)⟩
  exact ⟨.inr s,fun t e => Or.inr ⟨(Sum.inr.inj e).symm,mem_filter.mpr
    ⟨mem_univ _,ok,D,f.1,f.2.1,f.2.2,low⟩⟩⟩
end
end MLWAS.FirstSet
