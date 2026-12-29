import Directed.MakeCompare
namespace Directed.Maker
open Finset Adaptive Fair
open scoped Classical
variable {V : Type} [Fintype V] [LinearOrder V] (G : V → V → Prop) [DecidableRel G]
    {L : ℚ} {C m : ℕ}

def cost (u : Finset V) := (univ \ u).card
def answer (us : List (Finset V)) : Finset V :=
  univ \ (us.argmin cost).getD ∅

theorem answer_spec {us : List (Finset V)} (h : us ≠ []) :
    (∃ u ∈ us, answer us = univ \ u) ∧ ∀ u ∈ us, (answer us).card ≤ (univ \ u).card := by
  cases e : us.argmin cost with
  | none => exact (h (List.argmin_eq_none.mp e)).elim
  | some y =>
    obtain ⟨hy,le,_⟩ := List.argmin_eq_some_iff.mp e
    simp only [answer,e,Option.getD_some]
    exact ⟨⟨y,hy,rfl⟩,le⟩

def rounds (n : ℕ) := n.log2+1

def algorithm (G : V → V → Prop) [DecidableRel G] (L : ℚ) (C : ℕ) :=
  let n := Fintype.card V
  (produce G (logarithmic n) L (rounds n*C)).bind (fun us => .emit (answer us))

theorem Matches.map {X Y : Type} {c : Code X} {p : Law X} {d : ℕ}
    (e : Matches c p d) (f : X → Y) :
    Matches (c.bind fun x => .emit (f x)) (p.bind fun i => .pure (f (p.out i))) d := by
  refine ⟨c.bind_ok _ e.ok (fun _ => trivial),
    (c.bind_depth _ (d:=0) (fun _ => le_rfl)).trans (by simpa using e.depth),?_⟩
  intro g
  rw [Code.bind_val,e.same,Law.chain]
  simp only [Law.pure_mean,Code.val]
  rfl

noncomputable def exceeds (n m : ℕ) (L : ℚ) (Y : Finset V) : Prop :=
  ((n:ℝ)/L)^3 * (Adaptive.overhead m (rounds n) (logTwo n))^2 < (Y.card:ℝ)^2

theorem algorithm_spec (hn : 2 ≤ Fintype.card V) (hl : 1 ≤ L) (hu : (L:ℝ) ≤ Fintype.card V)
    (he : (Fintype.card V:ℝ)^3 < logTwo (Fintype.card V)^m) (hc : 0 < C) :
    let n := Fintype.card V
    let c := algorithm G L C
    let d := Fair.height n (rounds n) C
    ∃ p, Original G (L:ℝ) (logTwo n) p ∧
      Printed G (logTwo n) (P0 G (L:ℝ)) univ (w0 (L:ℝ)) (1/(L:ℝ)) p ∧
      (let q := p.runs (rounds n*C)
       Fair.Exact (q.bind fun i => .pure (answer (q.out i))) c) ∧
      c.ok ∧ Work c d ∧ c.depth ≤ d ∧ leaves c ≤ 2^d ∧
      (∀ t Y, (metered t c).2 = .emit Y → Program.Transversal G (L:ℝ) Y) ∧
      c.val (fun Y => if exceeds n m L Y then 1 else 0) ≤ 1/(n:ℝ)^C := by
  intro n c d
  obtain ⟨p,r,pr,h⟩ := tree_spec G (logarithmic_spec (show 0 < n by unfold n; omega))
    (zero_lt_one.trans_le hl)
  have hD : n ≤ 2^rounds n := Nat.lt_log2_self.le
  obtain ⟨valid,fail⟩ := algorithm_two (by exact_mod_cast hl) hu hD (log_pos hn) he r C
  let q := p.runs (rounds n*C)
  have e : Matches c (q.bind fun i => .pure (answer (q.out i))) d :=
    (h.copies_spec (rounds n*C)).map answer
  have length (i : q.I) := runs_valid (p:=p) (fun u => Program.Transversal G (L:ℝ) (univ \ u)) valid (rounds n*C) i
  have good (i : q.I) : q.out i ≠ [] := by
    intro eq
    have eq' : (q.out i).length = rounds n*C := (length i).1
    rw [eq,List.length_nil] at eq'
    exact (Nat.mul_pos (Nat.succ_pos _) hc).ne eq'
  refine ⟨p,r,pr,e.exact,e.ok,e.work,e.depth,(size c).trans (Nat.pow_le_pow_right (by decide) e.depth),?_,?_⟩
  · intro t Y eq
    refine e.sound (Program.Transversal G (L:ℝ)) ?_ t Y ((meter t c).1.symm.trans eq)
    intro i
    change Program.Transversal G (L:ℝ) (answer (q.out i.1))
    obtain ⟨u,hu',eq'⟩ := (answer_spec (good i.1)).1
    rw [eq']
    exact (length i.1).2 u hu'
  · rw [e.same,Law.chain]
    simp only [Law.pure_mean]
    apply le_trans _ fail
    apply q.mono (f:=fun us => if exceeds n m L (answer us) then 1 else 0) (g:=fun us => if Fair.bad m (rounds n) (L:ℝ) (logTwo n) us then 1 else 0)
    intro i
    have hh : exceeds n m L (answer (q.out i)) → Fair.bad m (rounds n) (L:ℝ) (logTwo n) (q.out i) := by
      intro ht u hu'
      have le := (answer_spec (good i)).2 u hu'
      exact lt_of_lt_of_le ht (by gcongr)
    change (if exceeds n m L (answer (q.out i)) then (1:ℝ) else 0) ≤
      (if Fair.bad m (rounds n) (L:ℝ) (logTwo n) (q.out i) then 1 else 0)
    split_ifs with hx hy <;> norm_num
    exact (hy (hh hx)).elim
end Directed.Maker
