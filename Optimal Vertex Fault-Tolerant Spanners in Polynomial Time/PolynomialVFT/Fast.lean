import PolynomialVFT.Count

noncomputable section
namespace PolynomialVFT
open SimpleGraph Finset VFTSpanners
open scoped ENNReal
attribute [local instance] Classical.propDecidable
variable {V : Type} [DecidableEq V]

/-- Reachability from the first layer to layer t+1. Each constructor advances
one layer, either on a vertical arc or on one copy of an undirected edge. -/
inductive Layer (H : SimpleGraph V) (S : Finset V) : ℕ → V → V → Prop
  | zero {u} (h : u ∈ S) : Layer H S 0 u u
  | wait {t u v} : Layer H S t u v → Layer H S (t+1) u v
  | step {t u v z} : u ∈ S → H.Adj u z → Layer H S t z v → Layer H S (t+1) u v

omit [DecidableEq V] in
theorem layers {H : SimpleGraph V} {S : Finset V} {u v : V} {t : ℕ} :
    Layer H S t u v ↔ ∃ p : H.Walk u v, Inside S p ∧ p.length ≤ t := by
  constructor
  · intro h
    induction h with
    | zero h => exact ⟨.nil,by simpa [Inside],by simp⟩
    | wait _ ih =>
      obtain ⟨p,hp,hl⟩ := ih
      exact ⟨p,hp,by omega⟩
    | step h ha _ ih =>
      obtain ⟨p,hp,hl⟩ := ih
      exact ⟨.cons ha p,by simpa [Inside] using And.intro h hp,by simpa using hl⟩
  · rintro ⟨p,hp,hl⟩
    induction p generalizing t with
    | nil =>
      induction t with
      | zero => exact .zero (hp _ (by simp))
      | succ t ih => exact .wait (ih (by simp))
    | cons ha p ih =>
      cases t with
      | zero => simp at hl
      | succ t =>
        exact .step (hp _ (by simp)) ha (ih (fun x hx => hp x (by simp [hx]))
          (by simpa using hl))

variable {I : Type} [Fintype I]

def count {A : Type} [Fintype A] (P : A → Prop) := (univ.filter P).card

theorem count_mono {A : Type} [Fintype A] {P Q : A → Prop}
    (h : ∀ a, P a → Q a) : count P ≤ count Q :=
  card_le_card (monotone_filter_right _ fun a _ => h a)

def hits (S : I → Finset V) (e : Sym2 V) := count fun i => e.toFinset ⊆ S i

def clean (S : I → Finset V) (e : Sym2 V) (F : Finset V) :=
  count fun i => e.toFinset ⊆ S i ∧ Disjoint F (S i)

def no (S : I → Finset V) (t : ℕ) (E : Labels V) (e : Sym2 V) :=
  count fun i => e.toFinset ⊆ S i ∧
    ¬ ∃ u v, s(u,v) = e ∧ Layer (edgeGraph E) (S i) t u v

theorem no_eq (S : I → Finset V) (t : ℕ) (E : Labels V) (e : Sym2 V) :
    no S t E e = count (fun i => Votes t (S i) E e) := by
  simp only [no,layers,Votes,Reach]

/-- Algorithm 2 with reciprocal threshold d. Empty lists trigger insertion. -/
def fast (S : I → Finset V) (t d : ℕ) : Test V :=
  fun E e => hits S e ≤ d * no S t E e

variable [Fintype V]

/-- B bounds the inverse pair frequency in units of f². -/
structure Design (S : I → Finset V) (f A B d : ℕ) : Prop where
  small : ∀ i, f * (S i).card ≤ A * Fintype.card V
  many : ∀ e, ¬e.IsDiag → Fintype.card I ≤ B*f^2 * hits S e
  separate : ∀ e, ¬e.IsDiag → ∀ F : Finset V, F.card ≤ f → Disjoint F e.toFinset →
    hits S e ≤ d * clean S e F

def Result (G H : SimpleGraph V) (w : Sym2 V → ℝ) (k f C : ℕ) :=
  Stretch G H w (2*k-1) f ∧
    H.edgeFinset.card^k ≤ C^k*f^(k-1)*(Fintype.card V)^(k+1)

theorem fast_bound [Nonempty I] (G : SimpleGraph V) (w : Sym2 V → ℝ)
    (hw : ∀ e, 0 ≤ w e) (k f : ℕ) (hk : 1 ≤ k) (hf : 1 ≤ f)
    {S : I → Finset V} {A B d : ℕ} (hs : Design S f A B d) :
    Result G (output G w (fast S (2*k-1) d)) w k f (2*(B*d)*A^2) := by
  let T := fast S (2*k-1) d
  constructor
  · apply stretch_of_test G w T _ _ (by omega) hw
    intro e he hc
    obtain ⟨F,hF,hend,hvote⟩ := votes_of_failure (hw e)
      (fun _ hd => earlier (greedyInput_sorted G w) hd) hc
    unfold T fast
    rw [no_eq]
    exact (hs.separate e (G.not_isDiag_of_mem_edgeFinset (mem_edgeFinset.mpr he))
      F hF hend).trans (Nat.mul_le_mul_left _ (count_mono fun i hi => hvote _ hi.1 hi.2))
  · apply size_of_votes G w T k f A (B*d) hk hf S hs.small
    intro e he
    have h := (greedy_step G w T (input_mem he)).2.mp he
    unfold T fast at h
    rw [no_eq] at h
    have hl := hs.many e (G.not_isDiag_of_mem_edgeFinset (mem_edgeFinset.mpr (input_mem he)))
    exact (hl.trans (Nat.mul_le_mul_left _ h)).trans (by unfold T fast count; exact le_of_eq (by ring))

end PolynomialVFT
