import Source.Allowance
noncomputable section
namespace Directed.Source
open Finset Maker Witness Adaptive
open scoped Classical

theorem joint (k : ℕ) : ∃ N, ∀ n ≥ N, 4 ≤ n ∧ 4 ≤ digit n ∧
    0 ≤ factor n ∧ factor n ^ k ≤ n ∧ 1 ≤ ceiling n ∧ 32*ceiling n ≤ loss n ∧
    loss n ^ k ≤ n ∧ loss n ^ 3 ≤ n := by
  obtain ⟨a,ha⟩ := small k
  obtain ⟨b,hb⟩ := small 3
  obtain ⟨c,hc⟩ := subpoly k
  refine ⟨max (max a b) c,fun n h => ?_⟩
  obtain ⟨hn,d,u,l,p⟩ := ha n (by omega)
  exact ⟨hn,d,(hc n (by omega)).1,(hc n (by omega)).2,u,l,p,(hb n (by omega)).2.2.2.2⟩

variable {V : Type} [Fintype V] [LinearOrder V]
  {P : Finset (Pair V)} {U : Finset V} {w y : Weights V} {L : ℝ}
  {G : V → V → Prop} [DecidableRel G]

theorem raw {u : V → ℝ} {a b : V} (nn : ∀ x, 0 ≤ u x) (lt : Program.metric G u a b < 1) :
    ∃ l, Simple G a b l ∧ Program.metric G u a b = ∑ x ∈ l.toFinset, u x ∧
    ∀ S, Can G S a b → Program.metric G u a b ≤ ∑ x ∈ S, u x := by
  rcases Program.metric_spec G nn a b with e|⟨S,h,r⟩
  · exact False.elim (lt.ne e)
  obtain ⟨l,t,s⟩ := h.simple
  have p : l.toFinset ⊆ S := fun x hx => s x (List.mem_toFinset.mp hx)
  have c := t.1.can (S:=l.toFinset) (fun _ hx => List.mem_toFinset.mpr hx)
  exact ⟨l,t,le_antisymm (Program.metric_le nn c)
    ((sum_le_sum_of_subset_of_nonneg p (fun x _ _ => nn x)).trans_eq r.symm),
    fun _ ht => Program.metric_le nn ht⟩

theorem every_round {k : ℕ} (hn : 4 ≤ Fintype.card V) (hd : 4 ≤ digit (Fintype.card V))
    (hs : loss (Fintype.card V) ^ 3 ≤ Fintype.card V)
    (hl : 1 ≤ L) (hi : L ≤ Fintype.card V) (big : (Fintype.card V:ℝ) ≤ L^3)
    (p : Direct.History G (logTwo (Fintype.card V)) (P0 G L) univ (w0 L) (1/L) k U)
    (v : OK G P U w ((4:ℝ)^k/L)) (m : Min G P U ((4:ℝ)^k/L) y)
    (stay : W P U w ≤ logTwo (Fintype.card V) * W P U y) (pos : 0 < W P U w) :
    let n := Fintype.card V
    ∃ a b, Rel G U a b ∧ (W P U w)^2*L^3 ≤
      (n:ℝ)^3*(loss n * Q P (dist G w) (a,b))^2 := by
  have lp : 0 < L := by linarith
  obtain ⟨a,b,_⟩ := prices (by omega) hd
  have u := b.trans ((pow_le_pow_iff_left₀ (by linarith) lp.le (by decide : 3 ≠ 0)).mp (hs.trans big))
  have r := (log_range (by omega : 0 < Fintype.card V)).1
  exact lemma17 v (by positivity) a u hi big (next_factor hn hl p) m stay
    ((Nat.cast_nonneg _).trans r) pos
end Directed.Source
