import OriginPolicy
set_option autoImplicit false
namespace Bridge.Clean.Origin.Product
open Offline Hop Hop.Core Distance.Online
variable {P V H : Type} {E : Edge P V} {s : Rows P V} {ps : List P} {vs : List V}
    {r : P} {k : Nat}

/-- Nonterminal (v,h) survives iff live v h. A positive number of
nonterminals is mandatory. The private endpoints impose only incidence
and first/last layer constraints. No row-extremity test is imposed. -/
structure Route (E : Edge P V) (s : Rows P V) (r : P) (k : Nat)
    (layer : P → Nat → H → Prop) (live : V → H → Prop)
    (v : Nat → V) (w : Nat → H) (labels : Nat → P) (m : Nat) : Prop where
  start : inc s r (v 0) ∧ layer r 0 (w 0)
  endAt : inc s r (v m) ∧ layer r k (w m)
  survives : ∀ i, i≤m → live (v i) (w i)
  edge : ∀ i, i<m → E (labels i) (v i) (v (i+1)) ∧
    ∃ j, j<k ∧ layer (labels i) j (w i) ∧ layer (labels i) (j+1) (w (i+1))

variable {layer : P → Nat → H → Prop} {live : V → H → Prop}
    {v : Nat → V} {w : Nat → H} {labels : Nat → P} {m : Nat}

theorem observation55 (d : Data E s ps vs) (a : Absolute E) (g : DAG E)
    (unique : ∀ i j h, layer r i h → layer r j h → i=j)
    (b : Route E s r k layer live v w labels m) :
    (∀ i, i<m → labels i=r) ∧ m=k := by
  have tail : ∀ t i, i+t=m → Travel (jumps E) (v i) (v m) t := by
    intro t
    induction t with
    | zero => intro i e; rw [show i=m by omega];exact .nil _
    | succ t ih =>
      intro i e
      exact .step ⟨_,(b.edge i (by omega)).1⟩ (ih (i+1) (by omega))
  have step : ∀ i, i<m → inc s r (v i) → labels i=r := fun i h l =>
    canonical d a g l b.endAt.1 (b.edge i h).1 (tail (m-(i+1)) (i+1) (by omega))
  have all : ∀ i, i≤m → inc s r (v i) ∧ layer r i (w i) := by
    intro i
    induction i with
    | zero => exact fun _ => b.start
    | succ i ih =>
      intro h
      obtain ⟨l,z⟩ := ih (by omega)
      obtain ⟨t,j,_,f,u⟩ := b.edge i h
      rw [step i h l] at t f u
      rw [unique j i _ f z] at u
      exact ⟨(d.sys.support t).2,u⟩
  exact ⟨fun i h => step i h (all i (by omega)).1,
    unique m k _ (all m (by omega)).2 b.endAt.2⟩

theorem lemma63 (onRow : ∀ i, i≤k → inc s r (v i))
    (ordered : ∀ i, i<k → E r (v i) (v (i+1)))
    (good : ∀ i, i≤k → ∃ h, layer r i h ∧ live (v i) h) :
    ∃ w, Route E s r k layer live v w (fun _ => r) k := by
  obtain ⟨u,_⟩ := good 0 (Nat.zero_le _)
  have h : ∀ i, ∃ z, i≤k → layer r i z ∧ live (v i) z := by
    intro i
    by_cases m : i≤k
    · obtain ⟨z,t⟩ := good i m
      exact ⟨z,fun _ => t⟩
    exact ⟨u,fun b => False.elim (m b)⟩
  let w := fun i => Classical.choose (h i)
  have t := fun i => Classical.choose_spec (h i)
  exact ⟨w,⟨onRow 0 (by omega),(t 0 (by omega)).1⟩,
    ⟨onRow k (by omega),(t k (by omega)).1⟩,fun i m => (t i m).2,
    fun i l => ⟨ordered i l,i,l,(t i (by omega)).1,(t (i+1) l).1⟩⟩

end Bridge.Clean.Origin.Product
