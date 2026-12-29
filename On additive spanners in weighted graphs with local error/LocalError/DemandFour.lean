import LocalError.DemandFinish
namespace LocalError.Pairwise
open Finset Ordered DP Network SimpleGraph
variable {n : ℕ}

def seventh (n : ℕ) := (chooseMin id ((List.range (n+1)).filter fun i => decide (n ≤ i^7))).getD 0

theorem seventh_spec (hn : 0 < n) :
    0 < seventh n ∧ n ≤ (seventh n)^7 ∧ (seventh n)^7 ≤ 2^7*n := by
  let L := (List.range (n+1)).filter fun i => decide (n ≤ i^7)
  have mem (i) : i ∈ L ↔ i ≤ n ∧ n ≤ i^7 := by simp [L]
  have hm : n ∈ L := (mem n).mpr ⟨le_rfl,by simpa using Nat.pow_le_pow_right hn (by decide : 1 ≤ 7)⟩
  unfold seventh
  cases h : chooseMin id L with
  | none => rw [(empty_iff ..).mp h] at hm; contradiction
  | some r =>
    obtain ⟨hl,l,a,he,_⟩ := first_min _ _ h
    obtain ⟨h1,h2⟩ := (mem r).mp (by rw [he];simp)
    have hr : 0 < r := by
      by_contra! h0
      rw [Nat.eq_zero_of_le_zero h0] at h2
      simp at h2
      omega
    have low (i) (hi : n ≤ i^7) : r ≤ i := by
      by_cases hu : i ≤ n
      · exact hl i ((mem i).mpr ⟨hu,hi⟩)
      omega
    obtain ⟨s,_,hs,hs'⟩ := rounding n 7 (by decide) hn
    change 0 < r ∧ n ≤ r^7 ∧ r^7 ≤ 2^7*n
    refine ⟨hr,h2,(Nat.pow_le_pow_left (low s hs) _).trans hs'⟩

def depth (p : ℕ) := p.log2+1

variable {V : Type} [Fintype V] [DecidableEq V]

def construct (G : SimpleGraph V) [DecidableRel G.Adj] (vs : List V) (w : Sym2 V → ℚ)
    (P : Finset (V × V)) : Output V :=
  finish G vs w (depth P.card) P (seventh P.card)

theorem construct_spec {N : Network V} [DecidableRel N.G.Adj]
    {vs : List V} {w : Sym2 V → ℚ} (hv : ∀ v, v ∈ vs) (hd : vs.Nodup)
    (hw : ∀ e, (w e : ℝ) = N.w e) (P : Finset (V × V)) :
    let o := construct N.G vs w P
    N.Spans P o.edges 4 ∧ o.edges.card^7 ≤ 169887768^7 * (Fintype.card V)^7 * P.card^2 ∧
      o.slots ≤ depth P.card * ceiling (Fintype.card V) P.card := by
  by_cases hz : P = ∅
  · subst P
    simp [construct,depth,finish,Spans,Valid]
  obtain ⟨_,hp,hr⟩ := seventh_spec (card_pos.mpr (nonempty_iff_ne_empty.mpr hz))
  have hf : P.card < 128^depth P.card :=
    Nat.lt_log2_self.trans_le (Nat.pow_le_pow_left (by decide : 2 ≤ 128) _)
  obtain ⟨hH,hc,hs⟩ := finish_spec hv hd hw _ P _ hp hf
  refine ⟨hH,(Nat.pow_le_pow_left hc 7).trans ?_,hs⟩
  calc
    _ = (42471942 * Fintype.card V)^7 * ((seventh P.card)^7)^2 := by ring
    _ ≤ (42471942 * Fintype.card V)^7 * (2^7 * P.card)^2 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hr 2)
    _ = _ := by ring

def run (L : Table n) (P : Finset (Fin n × Fin n)) : Option (Output (Fin n)) :=
  if clean L then some (construct (graph L) (List.finRange n) (weight L) P) else none

theorem reject (L : Table n) (h : clean L = false) (P : Finset (Fin n × Fin n)) :
    run L P = none := by simp [run,h]

/-- Deterministic implementation of Theorem 1.4, including empty demand sets. -/
theorem run_spec (L : Table n) (h : clean L = true) (P : Finset (Fin n × Fin n)) :
    ∃ o, run L P = some o ∧ (model L h).Spans P o.edges 4 ∧
      o.edges.card^7 ≤ 169887768^7 * n^7 * P.card^2 ∧
      o.slots ≤ depth P.card * ceiling n P.card := by
  let _ : DecidableRel (model L h).G.Adj := inferInstanceAs (DecidableRel (graph L).Adj)
  have hb := construct_spec (N := model L h) (w := weight L) List.mem_finRange
    (List.nodup_finRange n) (fun _ => rfl) P
  rw [run,ite_eq_left h]
  have hc := hb.2
  rw [Fintype.card_fin] at hc
  exact ⟨_,rfl,hb.1,hc⟩

end LocalError.Pairwise
