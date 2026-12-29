import LocalError.RelaxProof
namespace LocalError.DP
open Finset SimpleGraph Network Ordered
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
  {w : Sym2 V → ℚ} {vs : List V} {t : V} {H : Finset (Sym2 V)} {k : ℕ}

def table (G : SimpleGraph V) [DecidableRel G.Adj] (vs : List V) (w : Sym2 V → ℚ)
    (H : Finset (Sym2 V)) (t : V) (k : ℕ) :=
  sweep G vs w H t k (Fintype.card V - 1)

def extra (H : Finset (Sym2 V)) (k : ℕ) (T : Stage G t) (s : V) : Finset (Sym2 V) :=
  match fetch (s,k) T.rows with
  | none => ∅
  | some p => (p.edges.filter (fun e => decide (e ∉ H))).toFinset

structure Output (V : Type) where
  edges : Finset (Sym2 V)
  slots : ℕ

def links (G : SimpleGraph V) [DecidableRel G.Adj] (vs : List V) (w : Sym2 V → ℚ)
    (H : Finset (Sym2 V)) (k : ℕ) (A : Finset V) (t : V) : Output V :=
  let T := table G vs w H t k
  ⟨A.biUnion (extra H k T),T.slots⟩

variable {N : Network V} [DecidableRel N.G.Adj]

omit [DecidableEq V] [Fintype V] [DecidableRel N.G.Adj] in
theorem compare {s : V} (hw : ∀ e, (w e : ℝ) = N.w e)
    {p r : N.G.Walk s t} (h : score w r ≤ score w p) :
    N.cost r < N.cost p ∨ N.cost r = N.cost p ∧ r.length ≤ p.length := by
  rw [← price_cast hw,← price_cast hw]
  simpa [score] using Prod.Lex.le_iff.mp h

theorem extra_spec (hv : ∀ v, v ∈ vs) (hw : ∀ e, (w e : ℝ) = N.w e)
    (H : Finset (Sym2 V)) (k : ℕ) (s t : V) :
    let E := extra H k (table N.G vs w H t k) s
    N.Valid E ∧ E.card ≤ k ∧ N.Bridges H (H ∪ E) s t k := by
  let T := table N.G vs w H t k
  have h : Best H w (Fintype.card V-1) k (fetch (s,k) T.rows) := sweep_best hv le_rfl
  have aux (p : N.G.Walk s t) (hp : missing H p ≤ k) :
      ∃ r, fetch (s,k) T.rows = some r ∧ N.cost r ≤ N.cost p := by
    obtain ⟨hc,hp'⟩ := bypass_bounds (H := H) p
    have hl : p.bypass.length ≤ Fintype.card V - 1 := by
      have := p.bypass_isPath.length_lt
      omega
    obtain ⟨r,hr,hm⟩ := h.2 p.bypass ⟨hl,hc.trans hp⟩
    refine ⟨r,hr,le_trans ?_ hp'⟩
    exact (compare hw hm).elim LT.lt.le fun hh => hh.1.le
  change let E := extra H k T s; _
  unfold extra
  cases he : fetch (s,k) T.rows with
  | none =>
    refine ⟨by simp [Valid],by simp,?_⟩
    intro p hp
    obtain ⟨r,hr,_⟩ := aux p hp
    rw [he] at hr
    contradiction
  | some r =>
    refine ⟨buy_valid r,(buy_card r).trans (h.1 r he).2,?_⟩
    intro p hp
    obtain ⟨a,ha,hl⟩ := aux p hp
    obtain rfl := Option.some.inj (ha.symm.trans he)
    exact ⟨_,buy_uses _ subset_union_left subset_union_right,hl⟩

theorem links_spec (hv : ∀ v, v ∈ vs) (hw : ∀ e, (w e : ℝ) = N.w e)
    (H : Finset (Sym2 V)) (k : ℕ) (A : Finset V) (t : V) :
    let J := (links N.G vs w H k A t).edges
    N.Valid J ∧ J.card ≤ A.card*k ∧
      ∀ K, H ⊆ K → J ⊆ K → ∀ s ∈ A, N.Bridges H K s t k := by
  have h (s : V) := extra_spec hv hw H k s t
  refine ⟨validUnion _ (fun s => (h s).1),card_biUnion_le_card_mul A _ k
    (fun s _ => (h s).2.1),?_⟩
  intro K hH hJ s hs p hp
  exact ((h s).2.2 p hp).mono (union_subset hH ((inUnion _ hs).trans hJ))
end LocalError.DP
