import Directed.TiePrefix
namespace Directed.Ties
open Finset Adaptive Fair Maker
variable {V : Type} [Fintype V] [LinearOrder V] (G : V → V → Prop) [DecidableRel G]
    (s : Policy V) (past : List (Finset V)) (log : Log V)
    {P : Finset (Pair V)} {U : Finset V} {B L : ℚ} {w : Family V} {ρ : ℝ}
    {cmp : ℚ → ℚ → Bool}

open scoped Classical
def continuing (w : Family V) (B : ℚ) (cmp : ℚ → ℚ → Bool) : Continue V :=
  fun h A X => !(cmp (weight A X w) (weight A X (propose s past h A X w B)))

omit [Fintype V] in
theorem retained (hh : continuing s past w B cmp log P U = true) :
    refresh s past log cmp P U w B = (w,B) := by
  simp only [continuing,Bool.not_eq_true'] at hh
  simp [refresh,hh]

def gate (w : Family V) (B : ℚ) (cmp : ℚ → ℚ → Bool) (first : ℕ) : Continue V :=
  fun h P U => decide (h.length = first) || continuing s past w B cmp h P U

omit [Fintype V] in
theorem entered (w : Family V) (B : ℚ) (cmp : ℚ → ℚ → Bool) :
    gate s past w B cmp log.length log P U = true := by simp [gate]

omit [Fintype V] in
theorem subsequent (d : ℕ) (h : d < log.length) :
    gate s past w B cmp d log P U = true ↔
      cmp (weight P U w) (weight P U (propose s past log P U w B)) = false := by
  simp [gate,continuing,h.ne']

theorem survival (v : OK G P U (real w) B) (keep : Continue V) (a b : V)
    {k : ℕ} (hk : k ≤ P.card) :
    let c := prefixCode G w keep k log P U
    c.val (alive G a b) ≤ (1-Q P (dist G (real w)) (a,b)/P.card)^k ∧
    ∀ bits, c.seen bits (alive G a b) ≤ (1-Q P (dist G (real w)) (a,b)/P.card)^k := by
  obtain ⟨ok,_,q⟩ := joint G log keep a b v k
  have e := lemma16 q v hk
  exact ⟨e,fun bits => (Code.bracket ok bits (f:=alive G a b)
    (fun _ => by unfold alive; split <;> norm_num)).1.trans e⟩

theorem current (h : Legal G s) (test : Test cmp ρ) (v : OK G P U (real w) B)
    (hb : (0:ℝ) ≤ B) (a b : V) {k : ℕ} (hk : k ≤ P.card) :
    let e := refresh s past log cmp P U w B
    let c := prefixCode G e.1 (gate s past e.1 e.2 cmp log.length) k log P U
    c.val (alive G a b) ≤ (1-Q P (dist G (real e.1)) (a,b)/P.card)^k := by
  intro e _
  have u : OK G P U (real e.1) e.2 := ((refresh_spec G s past log h test v hb).valid v hb).1
  exact (survival G log u _ a b hk).1
end Directed.Ties
