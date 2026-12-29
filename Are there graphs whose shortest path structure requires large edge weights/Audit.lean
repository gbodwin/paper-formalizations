import Chain
import AllSizes
import Perturb
import Printed
import Lean.Util.CollectAxioms

open BBW
set_option autoImplicit false

example {V : Type} [Fintype V] {E : V → V → Prop} {w : Weight V}
    (dag : Acyclic E) (ne : ∃ x y, E x y) (pos : Positive E w) :
    ∃ h : Weight V, Positive E h ∧ Preserves E w h ∧ Preserves E h w ∧
        ∃ r, Aspect E h r ∧ r ≤ (Fintype.card V : ℝ) + 1 :=
  theorem13 dag ne pos

example (m : ℕ) (hm : 2 ≤ m) :
    Fintype.card (Chain.Vertex m) = m+1 ∧ Acyclic (@Chain.Arc m) ∧
    Positive (@Chain.Arc m) Chain.unitChain ∧
    ∀ h : Weight (Chain.Vertex m), Positive Chain.Arc h →
      Preserves Chain.Arc Chain.unitChain h →
      ∃ r, Aspect Chain.Arc h r ∧ (m : ℝ) < r :=
  Chain.matching m hm

#check theorem13
#check theorem13_all
#check lemma41
#check lemma42
#check Chain.matching
#print axioms theorem13
#print axioms Chain.matching

open BBW.Cycles
open BBW.Grid
example (n : ℕ) (hn : 12 ≤ n) : Lower n 1 1 (2^(n/6)) false false := all14 n hn
example (n : ℕ) (hn : 20 ≤ n) : Lower n 1 1 (2^(n/10)) false true := all15 n hn
example (n : ℕ) (hn : 12 ≤ n) (a : ℝ) : Lower n 1 a (2^(n/6)) false false := all17 n hn a
example (n : ℕ) (hn : 20 ≤ n) {e : ℝ} (he : e ≤ 1/12) :
    Lower n 1 (1+e) (2^(n/10)) false true := all18 n hn e he
example (aH aG : ℝ) (hH : 1 < aH) (hG : 1 < aG) :
    ∃ T : ℕ, ∀ n : ℕ, T ≤ n → Lower n aH aG (aH^(n.sqrt/3)) true false :=
  all110 hH hG

#check Directed.printed21
#check Directed.printed23
#check Undirected.printed31
#check Undirected.printed33
#check Grid.strips
#check Grid.grow
#check Directed.lemma21
#check Directed.lemma23
#check Undirected.lemma31
#check Undirected.lemma33
#check Grid.lemma51
#check Grid.lemma52
#check Grid.lemma53
#check Grid.finite_grid
#check Grid.theorem110
#check Grid.equation3
#check Ties.repaired
#check Ties.perturb
#check Ties.reduction
#check Ties.corrected3
#print axioms Ties.perturb
#print axioms Ties.corrected3
#check all14
#check all15
#check all17
#check all18
#check all110
#print Lower
#print Pad.Forces
#print axioms all14
#print axioms all15
#print axioms all17
#print axioms all18
#print axioms all110
#print axioms Ties.repaired
#check Directed.theorem14
#check Directed.theorem17
#check Undirected.theorem15
#check Undirected.theorem18
#check lemma22
#check lemma32
#print axioms Directed.theorem17
#print axioms Undirected.theorem18

open Lean
run_cmd do
  let env ← getEnv
  let mut count : Nat := 0
  let mut modules : Nat := 0
  for name in env.header.moduleNames, data in env.header.moduleData do
    if #[`Paths,`Weights,`DAG,`Chain,`Cycles,`Unique,`Directed,`Undirected,`Grid,`Boundary,`Growth,`Asymptotic,`Padding,`AllSizes,`Ties,`Printed,`Perturb].contains name then
      modules := modules + 1
      for decl in data.constNames do
        let axs ← collectAxioms decl
        for a in axs do
          unless #[`propext,`Classical.choice,`Quot.sound].contains a do
            throwError "Unexpected axiom {a} in {decl}"
        count := count + 1
      logInfo m!"Audited {data.constNames.size} constants in {name}"
  unless modules == 17 && count > 0 do throwError "No declarations checked"
  logInfo m!"Recursive axiom audit passed for {count} declarations."
