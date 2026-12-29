import LocalError.Drive

namespace LocalError.Finish
open SimpleGraph Finset Network Ordered LocalError.Pairwise
variable {V : Type} [DecidableEq V] [Fintype V] {N : Network V} [DecidableRel N.G.Adj]
  {vs : List V} {w : Sym2 V → ℚ} {R : ℕ}

def assemble (G : SimpleGraph V) [DecidableRel G.Adj] (vs : List V) (w : Sym2 V → ℚ)
    (H : Edges V) (P : Finset (V × V)) (six : Bool) (ε : ℚ) (m : ℕ) :=
  let A := rows G vs w H m P
  let D := read A
  let I := H ∪ P.biUnion (fun z => (D z).paid)
  let b := dispatch G vs w D (base six + ε) P.card P I
  {b with slots := (A.map (fun (x : (V × V) × Job V × ℕ) => x.2.2)).sum + b.slots}

def Counters (n p : ℕ) (o : Result V) :=
  o.visits = p ∧ o.adds ≤ p ∧ 2*o.select = p*(p+1) ∧ o.slots = 2*p*DP.scans n 0

theorem assemble_counts (G : SimpleGraph V) [DecidableRel G.Adj] (hv : ∀ v, v ∈ vs) (hd : vs.Nodup)
    (w : Sym2 V → ℚ) (H : Edges V) (P : Finset (V × V)) (six : Bool) (ε : ℚ) (m : ℕ) :
    Counters (Fintype.card V) P.card (assemble G vs w H P six ε m) := by
  let A := rows G vs w H m P
  let D := read A
  let I := H ∪ P.biUnion (fun z => (D z).paid)
  have hl : vs.length = Fintype.card V := by
    rw [← List.toFinset_card_of_nodup hd,show vs.toFinset = univ by ext;simp [hv],card_univ]
  have cost (l : List (V × V)) :
      ((l.map (record G vs w H m)).map (fun (x : (V × V) × Job V × ℕ) => x.2.2)).sum = l.length * DP.scans (Fintype.card V) 0 := by
    induction l with
    | nil => simp
    | cons z l ih =>
      rw [List.map_cons,List.map_cons,List.sum_cons,ih,List.length_cons,Nat.succ_mul]
      simp only [record,peakSweep_charge,hl,DP.scans]
      ring
  obtain ⟨h1,h2,h3,h4⟩ := work (G := G) hv hd w D (base six+ε) P.card P I rfl
  refine ⟨h1,h2,h3,?_⟩
  unfold assemble rows
  dsimp only
  unfold I D A rows at h4
  rw [cost,active_length hv hd,h4]
  ring

theorem assemble_spec (hv : ∀ v, v ∈ vs) (hw : ∀ e, (w e : ℝ) = N.w e)
    (P : Finset (V × V)) (six : Bool) (ε : ℚ) (he : 0 ≤ (ε:ℝ))
    (hr : 8 ≤ R*(ε:ℝ)) (d m : ℕ) :
    let J := (assemble N.G vs w (seed N.G vs w d) P six ε m).edges
    let M := scale six d*(m+1)
    N.Spans P J (base six+(ε:ℝ)) ∧
      M*J.card ≤ M*(Fintype.card V*d+P.card*(2*m))+72*(Fintype.card V*(Fintype.card V*(R+1))) := by
  let H := seed N.G vs w d
  let D := read (rows N.G vs w H m P)
  let F := fun z => (job N.G vs w H m z).paid
  let I := H ∪ P.biUnion (fun z => (D z).paid)
  obtain ⟨vh,hc,L⟩ := seed_spec hv hw d
  have ok (z) (hz : z ∈ P) : D z = job N.G vs w H m z := lookup hv _ _ _ _ hz
  have eq : I = H ∪ P.biUnion F := by
    unfold I
    rw [Finset.biUnion_congr (rfl : P = P) (show ∀ z ∈ P, (D z).paid = F z by intro z hz;rw [ok z hz])]
  have facts := job_spec hv hw L m six ε he hr
  have vi : N.Valid I := by
    rw [eq]
    exact vh.union (validUnion P (fun z => (facts z).1))
  have ci : I.card ≤ Fintype.card V*d+P.card*(2*m) := by
    rw [eq]
    exact (card_union_le _ _).trans (Nat.add_le_add hc
      (card_biUnion_le_card_mul P F _ (fun z _ => (facts z).2.1)))
  obtain ⟨sp,hb⟩ := drive hv hw L m six ε he hr P I subset_union_left vi D ok
    (fun z hz e he => mem_union_right _ (mem_biUnion.mpr ⟨z,hz,he⟩))
  exact ⟨sp,hb.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ ci) _)⟩
end LocalError.Finish
