import Light29
set_option autoImplicit false
open Hierarchy Modular21 Periodic61 Unequal Terminal
open scoped Classical
noncomputable section
namespace Tower
variable {l t γ r d h D : ℕ} {V X Y : Type} (F J : Alphabet l)
  (P : Unequal.Ports F J V)


namespace Star
open Fintype
variable [Fintype V] {E : V → V → Prop} {H : V → ℕ}

/-- Each slot names one undirected half-unit spoke. Biclique centers are
shared. Direct edges may also be subdivided at a private midpoint. -/
structure System (E : V → V → Prop) (H : V → ℕ) where
  Hub : Type
  Slot : Type
  fin : Fintype Slot
  tip : Slot → V
  hub : Slot → Hub
  small : @card Slot fin ≤ 4*card V
  full : ∀ u v, E u v → ∃ i j, tip i=u ∧ tip j=v ∧ hub i=hub j
  tight : ∀ i j, hub i=hub j → near (H (tip i)) (H (tip j))

variable (S : System E H)
def cross (u v : V) := ∃ i j, S.tip i=u ∧ S.tip j=v ∧ S.hub i=S.hub j

theorem exactTests {u v} (lo : H u=0) (hi : H v=d) (w : Walk E u v d) :
    Walk (cross S) u v d ∧ ∀ n, Walk (cross S) u v n → d≤n := by
  refine ⟨w.mono S.full,fun n p => ?_⟩
  have b := p.lower H (by rintro _ _ ⟨i,j,rfl,rfl,h⟩;exact (S.tight i j h).2)
  omega

def base (X : Type) [Fintype X] :
    System (allEdges (complete X)) (fun x => if x.1 then 1 else 0) where
  Hub := Unit
  Slot := Bool × X
  fin := inferInstance
  tip := id
  hub _ := ()
  small := by change card (Bool × X) ≤ _;omega
  full u v _ := ⟨u,v,rfl,rfl,rfl⟩
  tight i j _ := by dsimp [near];split_ifs <;> omega

def extend {W : Type} [Fintype W] (f : W → ℕ) :
    System (Dummy.padded E) (Sum.elim H f) where
  Hub := S.Hub
  Slot := S.Slot
  fin := S.fin
  tip i := .inl (S.tip i)
  hub := S.hub
  small := by rw [Fintype.card_sum];have := S.small;omega
  full u v h := by
    obtain ⟨x,y,rfl,rfl,e⟩ := h
    obtain ⟨i,j,rfl,rfl,g⟩ := S.full _ _ e
    exact ⟨i,j,rfl,rfl,g⟩
  tight := S.tight

end Star
end Tower
end
