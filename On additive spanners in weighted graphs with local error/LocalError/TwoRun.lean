import LocalError.TwoMap
namespace LocalError.TwoDP
open SimpleGraph Finset Network Ordered
variable {V : Type} [DecidableEq V] [Fintype V] {vs : List V} {w : Sym2 V → ℚ}
  {n : ℕ}

def volume (n : ℕ) (o : Result V) := (o.targets.card+o.centers.card)*DP.scans n 0

theorem assemble_work (G : SimpleGraph V) [DecidableRel G.Adj] (hv : ∀ v, v ∈ vs)
    (hd : vs.Nodup) (w : Sym2 V → ℚ) (P : Finset (V × V)) (d : ℕ) :
    let o := TwoDP.assemble G vs w P d
    Bill.ok (Fintype.card V-1) (volume (Fintype.card V) o) o.bill := by
  let S := P.image Prod.snd
  let R := (TwoDP.assemble G vs w P d).centers
  have hp : Bill.ok (Fintype.card V-1) (S.card * DP.scans (Fintype.card V) 0)
      (charge (store vs S (peaks G vs w))) := by
    rw [← size_eq hv hd S (peaks G vs w)]
    exact store_work hv hd S (fun _ _ => LocalError.Pairwise.key w :
      (t s : V) → G.Walk s t → _)
  have hh : Bill.ok (Fintype.card V-1) (R.card * DP.scans (Fintype.card V) 0)
      (charge (store vs R (hops G vs w))) := by
    rw [← size_eq hv hd R (hops G vs w)]
    exact store_work hv hd R (fun _ _ => DP.score w : (t s : V) → G.Walk s t → _)
  have hb := Bill.merge hp hh
  rw [← Nat.add_mul] at hb
  exact hb

def build (G : SimpleGraph V) [DecidableRel G.Adj] (vs : List V) (w : Sym2 V → ℚ)
    (P : Finset (V × V)) : Result V :=
  if P = ∅ then ⟨∅,∅,∅,⟨0,0⟩⟩ else TwoDP.assemble G vs w P (degree P.card)

theorem build_spec {N : Network V} [DecidableRel N.G.Adj]
    (hv : ∀ v, v ∈ vs) (hdv : vs.Nodup) (hw : ∀ e, (w e : ℝ) = N.w e)
    (P : Finset (V × V)) :
    let n := Fintype.card V
    let o := TwoDP.build N.G vs w P
    N.Spans P o.edges 2 ∧ o.edges.card^3 ≤ 16^3*n^3*P.card ∧
      o.targets = P.image Prod.snd ∧ o.centers.card ≤ degree P.card ∧
      Bill.ok (n-1) (volume n o) o.bill := by
  by_cases h : P = ∅
  · subst P
    simp [TwoDP.build,Spans,Valid,Bill.ok]
  rw [TwoDP.build,ite_eq_right h,degree_spec]
  have hp := card_pos.mpr (nonempty_iff_ne_empty.mpr h)
  obtain ⟨hd,hu⟩ := roundCube P.card
  have hd' : 0 < cubeRootUp P.card := by
    by_contra! he
    rw [Nat.eq_zero_of_le_zero he] at hd
    simp only [zero_pow (by decide : (3 : ℕ) ≠ 0)] at hd
    omega
  obtain ⟨hH,hh,hr⟩ := TwoDP.assemble_spec hv hw P _ hd' hd
  refine ⟨hH,(Nat.pow_le_pow_left hh 3).trans ?_,rfl,hr,assemble_work _ hv hdv _ _ _⟩
  rw [mul_pow]
  exact (Nat.mul_le_mul_left _ hu).trans (le_of_eq (by ring))

def run (L : Table n) (P : Finset (Fin n × Fin n)) : Option (Result (Fin n)) :=
  if clean L then some (TwoDP.build (graph L) (List.finRange n) (weight L) P) else none

theorem invalid (L : Table n) (h : clean L = false) (P : Finset (Fin n × Fin n)) :
    TwoDP.run L P = none := by simp [TwoDP.run,h]

/-- Executable Theorem 1.3 with one table per distinct destination and one per chosen root. -/
theorem run_spec (L : Table n) (h : clean L = true) (P : Finset (Fin n × Fin n)) :
    ∃ o, TwoDP.run L P = some o ∧ (∀ r ∈ L, weight L r.1 = r.2) ∧
      (model L h).Spans P o.edges 2 ∧ o.edges.card^3 ≤ 16^3*n^3*P.card ∧
      o.targets = P.image Prod.snd ∧ o.centers.card ≤ degree P.card ∧
      Bill.ok (n-1) (volume n o) o.bill ∧ volume n o ≤ 2*n*((n-1)*(n*n)) := by
  let _ : DecidableRel (model L h).G.Adj := inferInstanceAs (DecidableRel (graph L).Adj)
  have hb := TwoDP.build_spec (N := model L h) (w := weight L) List.mem_finRange
    (List.nodup_finRange n) (fun _ => rfl) P
  rw [TwoDP.run,ite_eq_left h]
  obtain ⟨hv,he,ht,hr,hw⟩ := hb
  rw [Fintype.card_fin] at he hw
  refine ⟨_,rfl,entry L h,hv,he,ht,hr,hw,?_⟩
  simp only [volume,DP.scans,zero_add,mul_one,two_mul]
  apply Nat.mul_le_mul_right
  have upper (S : Finset (Fin n)) : S.card ≤ n := by simpa using card_le_univ S
  exact Nat.add_le_add (upper _) (upper _)

end LocalError.TwoDP
