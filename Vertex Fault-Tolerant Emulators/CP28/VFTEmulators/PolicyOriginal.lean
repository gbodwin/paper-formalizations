import VFTEmulators.PolicyExact

namespace VFTEmulators.Policy
open Finset
open scoped Classical ENNReal
noncomputable section
variable {V : Type} [DecidableEq V] [Fintype V] {d f : ℕ}

variable (Y : Live.Input V)
def demand (g : ℕ) (s : State V) (e : Sym2 V) :=
  forces Y.G s.2 (undirected Y.W) g 5 (orientation e).1 (orientation e).2

/-- An exact graph-aware response function, with no look-ahead into random draws. -/
structure Selector where
  get : ℕ → State V → Sym2 V → Finset V
  valid : ∀ g s e, (∃ F, demand Y g s e F) → demand Y g s e (get g s e)

def original (R : Selector Y) : Input V where
  toInput := Y
  rule := fun g s e F => demand Y g s e F ∧ F = R.get g s e
  protect := id
  accept := by
    rintro g s e F _ ⟨⟨sz,hx,hy,far⟩,_⟩
    refine ⟨sz,hx,hy,?_⟩
    rw [unitW,mul_one]
    by_contra! h
    apply far.not_ge
    apply prefix_price (A:=light Y e) (filter_subset ..) _ h
    intro i j m
    unfold undirected
    rw [orient_eq]
    exact (mem_filter.mp m.2).2
  skip := by
    intro g s e _ no F hF hx hy
    by_contra! far
    exact no ⟨_,R.valid g s e ⟨F,hF,hx,hy,far⟩,rfl⟩

def exactStep (R : Selector Y) (g : ℕ) (c : Coins V d) (s : State V) (e : Sym2 V) :=
  if ∃ F, demand Y g s e F then
    let history := s.1 ++ [e]
    (history, insert e s.2 ∪ pairs d (Input.toss c) history (orientation e).1
      (orientation e).2 (R.get g s e))
  else s

theorem exact_step (R : Selector Y) (g : ℕ) (c : Coins V d) :
    (original Y R).next g c = exactStep Y R g c := by
  funext s e
  unfold Input.next Input.step exactStep
  dsimp only
  split
  next yes =>
    have w : demand Y g s e yes.choose ∧ yes.choose = R.get g s e := yes.choose_spec
    rw [ite_eq_left (show ∃ F, demand Y g s e F from ⟨_,w.1⟩),w.2]
  next no =>
    have miss : ¬ ∃ F, demand Y g s e F := fun m => no ⟨_,show demand Y g s e _ ∧ _ from ⟨R.valid g s e m,rfl⟩⟩
    rw [ite_eq_right miss]

local notation "N" => Fintype.card V
theorem any_selector (R : Selector Y) (hf : 0 < f) (hn : 0 < N) :
    let law := Input.paperCoin f hf hn
    let out := fun w : Coins V 2 => (Y.order.foldl (exactStep Y R f w) ([],∅)).2
    law.p 0 = 1 / Input.scale N f ^ 2 ∧
    Law.prob law (univ : Finset (Coins V 2)) = 1 ∧
    (∀ w, Emulator Y.G (out w) (undirected Y.W) f 5) ∧
    ∃ B : Finset (Coins V 2), ((N:ℝ)+1)^7 * Law.prob law B ≤ 1 ∧
      ∀ w ∉ B, ((out w).card : ℝ) ≤ Input.sizeLimit N f := by
  simp only [← exact_step]
  exact (original Y R).lemma_2_7 f hf hn

end
end VFTEmulators.Policy
