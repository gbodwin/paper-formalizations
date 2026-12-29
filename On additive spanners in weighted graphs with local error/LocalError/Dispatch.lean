import LocalError.Job

namespace LocalError.Finish
open SimpleGraph Finset Network Ordered LocalError.Pairwise
variable {V : Type} [DecidableEq V] [Fintype V]
  {G : SimpleGraph V} {N : Network V} {vs : List V} {w : Sym2 V → ℚ} {d R : ℕ}

structure Result (V : Type) where
  edges : Edges V
  slots : ℕ
  select : ℕ
  visits : ℕ
  adds : ℕ

def priority (D : Job V) := toLex (D.peak,D.len)

def dispatch (G : SimpleGraph V) [DecidableRel G.Adj] (vs : List V) (w : Sym2 V → ℚ)
    (D : V × V → Job V) (c : ℚ) :
    ℕ → Finset (V × V) → Edges V → Result V
  | 0,_,K => ⟨K,0,0,0,0⟩
  | j+1,P,K =>
    let l := active vs P
    match chooseMin (fun z => priority (D z)) l with
    | none => ⟨K,0,l.length,0,0⟩
    | some z =>
      let a := D z
      let T := DP.table G vs w K z.2 0
      let ok := match DP.fetch (z.1,0) T.rows with
        | none => false
        | some p => decide (price w p ≤ a.len+c*a.peak)
      let J := if ok then K else K ∪ a.middle
      let b := dispatch G vs w D c j (P.erase z) J
      ⟨b.edges,T.slots+b.slots,l.length+b.select,1+b.visits,(if ok then 0 else 1)+b.adds⟩

omit [Fintype V] in
theorem next_job (hv : ∀ v, v ∈ vs) (D : V × V → Job V)
    {P : Finset (V × V)} (hp : 0 < P.card) :
    ∃ z ∈ P, chooseMin (fun z => priority (D z)) (active vs P) = some z ∧
      ∀ u ∈ P, (D z).peak ≤ (D u).peak ∧
        ((D z).peak = (D u).peak → (D z).len ≤ (D u).len) := by
  have mem (z : V × V) : z ∈ active vs P ↔ z ∈ P := by cases z;simp [active,hv]
  cases h : chooseMin (fun z => priority (D z)) (active vs P) with
  | none =>
    obtain ⟨z,hz⟩ := card_pos.mp hp
    have := (mem z).mpr hz
    rw [(empty_iff ..).mp h] at this
    contradiction
  | some z =>
    obtain ⟨hm,l,r,he,_⟩ := first_min _ _ h
    refine ⟨z,(mem z).mp (by rw [he];simp),rfl,?_⟩
    intro u hu
    rcases Prod.Lex.le_iff.mp (hm u ((mem u).mpr hu)) with hlt | ⟨eq,hj⟩
    · exact ⟨hlt.le,fun he => (hlt.ne he).elim⟩
    exact ⟨eq.le,fun _ => hj⟩

theorem work [DecidableRel G.Adj] (hv : ∀ v, v ∈ vs) (hd : vs.Nodup)
    (w : Sym2 V → ℚ) (D : V × V → Job V) (c : ℚ) (j : ℕ)
    (P : Finset (V × V)) (K : Edges V) (hp : P.card = j) :
    let o := dispatch G vs w D c j P K
    o.visits = j ∧ o.adds ≤ j ∧ 2*o.select = j*(j+1) ∧
    o.slots = j*DP.scans (Fintype.card V) 0 := by
  induction j generalizing P K with
  | zero => simp [dispatch]
  | succ j ih =>
    obtain ⟨z,hz,he,_⟩ := next_job hv D (P := P) (by omega)
    have hj : (P.erase z).card = j := by rw [card_erase_of_mem hz,hp];omega
    let b := (D z).len+c*(D z).peak
    let J := visit G vs w c K z (D z)
    obtain ⟨h1,h2,h3,h4⟩ := ih _ J hj
    rw [dispatch]
    dsimp only
    rw [he]
    let a := dispatch G vs w D c j (P.erase z) J
    change 1+a.visits = j+1 ∧ (if fits G vs w K z b then 0 else 1) + a.adds ≤ j+1 ∧
      2*((active vs P).length+a.select) = _ ∧ (DP.table G vs w K z.2 0).slots+a.slots = _
    have hl : vs.length = Fintype.card V := by
      rw [← List.toFinset_card_of_nodup hd,show vs.toFinset = univ by ext;simp [hv],card_univ]
    rw [h1,active_length hv hd,hp,h4,DP.table,DP.sweep_charge,hl]
    refine ⟨by omega,?_,?_,?_⟩
    · change a.adds ≤ j at h2
      split <;> omega
    · change 2*a.select = _ at h3
      rw [mul_add,h3];ring
    · unfold DP.scans;ring
end LocalError.Finish
