import LocalError.CellMeter
namespace LocalError.Meter
open SimpleGraph Ordered TwoDP DP Finset Bernoulli
variable {V A : Type} [DecidableEq V] [Fintype V] {N : Network V} [DecidableRel N.G.Adj]
    {j : ℕ} {vs : List V}

def count (S : Finset A) (f : A → Bill) : Bill :=
  ⟨∑ x ∈ S, (f x).tests, ∑ x ∈ S, (f x).terms⟩

theorem sum_ok {h : ℕ} {S : Finset A} {f : A → Bill} {s : A → ℕ}
    (h1 : ∀ i, Bill.ok h (s i) (f i)) : Bill.ok h (∑ i ∈ S, s i) (count S f) := by
  refine ⟨sum_le_sum (fun i _ => (h1 i).1),?_⟩
  simp only [count,mul_sum]
  exact sum_le_sum (fun i _ => (h1 i).2)

def columns (G : SimpleGraph V) [DecidableRel G.Adj] (vs : List V) (w : Sym2 V → ℚ)
    (H : Finset (Sym2 V)) (k : ℕ) (S : Finset V) :=
  count S fun t => (metered G vs w H t k (Fintype.card V-1)).bill

theorem columns_ok (hv : ∀ v, v ∈ vs) (hd : vs.Nodup) (w : Sym2 V → ℚ)
    (H : Finset (Sym2 V)) (k : ℕ) (S : Finset V) :
    Bill.ok (Fintype.card V-1) (S.card*scans (Fintype.card V) k) (columns N.G vs w H k S) := by
  have hl : vs.length = Fintype.card V := by
    rw [← List.toFinset_card_of_nodup hd,show vs.toFinset = univ by ext;simp [hv],card_univ]
  have hm := sum_ok (S := S) (fun t => metered_work (N := N) hv w H t k (Fintype.card V-1))
  simpa only [columns,scans,hl,sum_const,smul_eq_mul] using hm

def trial (G : SimpleGraph V) [DecidableRel G.Adj] (vs : List V) (w : Sym2 V → ℚ)
    (d k : ℕ) (f : PairTape V d) : Bill :=
  if completed vs f then
    (columns G vs w univ 0 (picked vs f.1)).plus (columns G vs w (seed G vs w d) k (picked vs f.2))
  else ⟨0,0⟩

theorem trial_ok (hv : ∀ v, v ∈ vs) (hd : vs.Nodup) (w : Sym2 V → ℚ)
    (d k : ℕ) (f : PairTape V d) :
    Bill.ok (Fintype.card V-1) (DP.one N.G vs w d k f).slots (trial N.G vs w d k f) := by
  have he : vs.toFinset = univ := by ext;simp [hv]
  rw [(one_spec N.G hd he w d k f).2.2.1,trial]
  split
  · exact Bill.merge (columns_ok hv hd w _ _ _) (columns_ok hv hd w _ _ _)
  · simp [Bill.ok]

def stack (G : SimpleGraph V) [DecidableRel G.Adj] (vs : List V) (w : Sym2 V → ℚ)
    (r : ℕ) (f : Stack V (r^2) j) :=
  count univ fun i => count univ fun a => trial G vs w (r^2) (Fintype.card V/r^4) (f i a)

theorem stack_ok (hv : ∀ v, v ∈ vs) (hd : vs.Nodup) (w : Sym2 V → ℚ)
    (r : ℕ) (f : Stack V (r^2) j) :
    Bill.ok (Fintype.card V-1) (DP.execute N.G vs w r f).slots (stack N.G vs w r f) := by
  let F := fun i a => DP.one N.G vs w (r^2) (Fintype.card V/r^4) (f i a)
  have hc := combine_spec fun i => combine (F i)
  have hi (i) := combine_spec (F i)
  unfold DP.execute
  rw [hc.2.2]
  simp_rw [fun i => (hi i).2.2]
  exact sum_ok fun i => sum_ok fun a => trial_ok hv hd w _ _ (f i a)
end LocalError.Meter
