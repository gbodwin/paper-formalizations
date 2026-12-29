import LocalError.LightProgram
namespace LocalError.Lamp
open SimpleGraph Finset Finish Ordered TwoDP
variable {V : Type} [DecidableEq V] [Fintype V] {N : Network V} [DecidableRel N.G.Adj]
  {vs : List V} {w : Sym2 V → ℚ}

def cost (n e : ℕ) (o : Lamp.Output V) :=
  o.treeScans + o.lightScans + 2*(n+1) + n + n*n + schedule n (n*n) e o.history.result

def ceiling (n e : ℕ) :=
  n*(2*n^2) + n*(n+2*n*n) + 2*(n+1) + n + n*n + allowance n (n*n) e

def Measured (G : SimpleGraph V) [DecidableRel G.Adj] (vs : List V) (w : Sym2 V → ℚ)
    (n : ℕ) (a : History V) :=
  a.result.probes = 0 ∧ Counters n (n*n) a.result.output ∧
    a.first.length = n*n ∧ a.later.length = n*n ∧
    Bill.ok (n-1) a.result.output.slots (bill G vs w a.first a.later)

theorem phase_work (N : Network V) [DecidableRel N.G.Adj] (hv : ∀ v, v ∈ vs) (hd : vs.Nodup)
    (w : Sym2 V → ℚ) (c : ℚ) (I : Edges V) :
    Measured N.G vs w (Fintype.card V) (phase N.G vs w c I) := by
  let n := Fintype.card V
  let A := tasks N.G vs w
  let P := (univ : Finset (V × V))
  let b := logSteps N.G vs w (Finish.read A) c P.card P I
  have hl : vs.length = n := by
    rw [← List.toFinset_card_of_nodup hd,show vs.toFinset = univ by ext;simp [hv],card_univ]
  have ha : A.length = n*n := by simp [A,tasks,List.product,List.length_flatMap,hl]
  have hp : P.card = n*n := by rw [card_univ,Fintype.card_prod]
  obtain ⟨eq,hb⟩ := erase_steps (G := N.G) (vs := vs) w (Finish.read A) c P.card P I
  have hs := work (G := N.G) hv hd w (Finish.read A) c P.card P I rfl
  rw [← eq] at hs
  obtain ⟨h1,h2,h3,h4⟩ := hs
  change b.1.visits = P.card at h1
  have h5 : b.2.length = n*n := hb.trans (h1.trans hp)
  have h6 : A.length*DP.scans n 0 + b.1.slots = 2*(n*n)*DP.scans n 0 := by
    rw [ha,h4,hp]
    unfold n
    ring
  have h7 : (A.map (fun x => x.1.2)).length = n*n := by rw [List.length_map,ha]
  rw [hp] at h1
  refine ⟨rfl,⟨h1,h2.trans hp.le,h3.trans (by rw [hp]),h6⟩,h7,h5,?_⟩
  have hh := bill_spec (N := N) hv hd w (A.map (fun x => x.1.2)) b.2
  dsimp only at hh
  rw [h7,h5,← two_mul,← h6] at hh
  exact hh

def Work (G : SimpleGraph V) [DecidableRel G.Adj] (vs : List V) (w : Sym2 V → ℚ)
    (n e : ℕ) (o : Lamp.Output V) :=
  o.tree.card ≤ n-1 ∧ o.treeScans ≤ (n-1)*(2*n^2) ∧ o.lightScans ≤ n*(n+2*n*n) ∧
  Measured G vs w n o.history ∧ Lamp.cost n e o ≤ Lamp.ceiling n e

theorem work_spec (hv : ∀ v, v ∈ vs) (hd : vs.Nodup) (hw : ∀ e, (w e : ℝ) = N.w e)
    (conn : ∀ x y, Nonempty (N.G.Walk x y)) (x : V) (four : Bool) (ε : ℚ) (e : ℕ) :
    Work N.G vs w (Fintype.card V) e (Lamp.compute N.G vs w x four ε) := by
  let n := Fintype.card V
  let o := Lamp.compute N.G vs w x four ε
  obtain ⟨_,hc,hb⟩ := Prim.build_spec hv hd hw conn x
  have hm : Measured N.G vs w n o.history := phase_work N hv hd w _ _
  have hs : o.lightScans ≤ n*(n+2*n*n) := by
    cases four
    · exact Nat.zero_le _
    have hp := (root_spec (by decide : 0 < 3) (Fintype.card_pos_iff.mpr (show Nonempty V from ⟨x⟩))).2.1
    apply (start_meter N.G hv hd w (root 3 n)).2.trans
    unfold n
    gcongr
  refine ⟨hc,hb,hs,hm,?_⟩
  have ht : o.treeScans ≤ n*(2*n^2) := hb.trans (Nat.mul_le_mul_right _ (Nat.sub_le _ _))
  have hk := budget e hm.2.1 (by rw [hm.1];omega)
  change Lamp.cost n e o ≤ Lamp.ceiling n e
  unfold Lamp.cost Lamp.ceiling
  gcongr
end LocalError.Lamp
