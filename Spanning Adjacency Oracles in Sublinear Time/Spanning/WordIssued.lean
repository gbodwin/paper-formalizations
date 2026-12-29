import Spanning.WordScreen

namespace Spanning.Stage.Word
open Finset Multi Scan GeneralRead Memory.CPU
variable {n r : ℕ} {I : Input n} {m : Mode} {hn : 2 ≤ n} {z : Seeds I m r}
    {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {D s b u t : K}

/-- Traverse the emitted list in its actual order. -/
noncomputable def issued (I : Input n) (hn : 2 ≤ n) (m : Mode) (r : ℕ) (z : Seeds I m r) :=
  visit I hn m r z (schedule I hn m (fun _ => false))

theorem issued_spec (I : Input n) (hn : 2 ≤ n) (m : Mode) (r : ℕ) (z : Seeds I m r) :
    (issued I hn m r z).steps = (visit I hn m r z univ.toList).steps ∧
    ∀ H, Checks m I (visit I hn m r z univ.toList).val H → Checks m I (issued I hn m r z).val H := by
  let xs := schedule I hn m (fun _ => false)
  have e := schedule_perm I hn m (fun _ => false)
  have eq := order_free I hn m r z xs e
  let v : Vertex n := ⟨0,by omega⟩
  refine ⟨(eq v v).1,fun H ok => verified _ _ _ _ ?_ ?_⟩
  · have h := ok.1
    intro c hc
    simp only [issued,visit,seq_val] at hc h
    split at hc
    · simp at hc
    rename_i no
    simp only [no,seq_val,ret_val,Option.some.injEq] at h hc
    subst c
    have a := h _ rfl
    have u := e.filterMap (fun i => (task I hn m r z i).val)
    simp only [Ready,(collect_exact ..).1] at a ⊢
    exact ⟨u.length_eq.trans_le a.1,fun l hl => a.2 l (u.mem_iff.mp hl)⟩
  · intro u w
    unfold issued
    rw [(eq u w).2]
    exact (ok.2 u w).1

theorem issued_bound (sp : 0 ≤ s) (root : s^2 = D) (avg : (volume I.graph:K) = n*D)
    (rt : (r:K) ≤ t) (ok : Success I hn m r z) :
    let v := issued I hn m r z
    (∃ H, Checks m I v.val H ∧ property I.graph hn m r H) ∧
      (v.steps:K) ≤ runtime n D (cutoff I hn m) s t := by
  obtain ⟨⟨H,check,g⟩,time⟩ := visit_bound sp root avg rt ok
  have e := issued_spec I hn m r z
  exact ⟨⟨H,e.2 _ check,g⟩,by rwa [e.1]⟩

variable [FloorSemiring K]
noncomputable def online (I : Input n) (hn : 2 ≤ n) (T : K) (x : RandomPair I T) :
    Memory.CPU.Task (Option (Code n)) := do
  let yes ← Screen.vote I x.1
  if yes then issued I hn .five 1 x.2 else pure none

omit [IsStrictOrderedRing K] in
theorem online_ok (I : Input n) (hn : 2 ≤ n) (T : K) (x : RandomPair I T) (time size : K)
    (ok : Outcome .five I time size (gated I hn T x)) :
    Outcome .five I time size (online I hn T x) := by
  simp only [gated,online,Outcome,seq_val,seq_steps] at ok ⊢
  split
  · rename_i yes
    simp only [yes,ite_true] at ok
    have a := issued_spec I hn .five 1 x.2
    obtain ⟨e,H,v,g⟩ := ok
    exact ⟨by rwa [a.1],H,a.2 _ v,g⟩
  · rename_i no
    rwa [ite_eq_right no] at ok

theorem online_result (I : Input n) (hn : 2 ≤ n) (sp : 0 ≤ s) (root : s^2 = D)
    (avg : (volume I.graph:K) = n*D) (rp : 0 < u) (ru : u ≤ 1)
    (nr : 1 ≤ (n:K)*u) (bp : 1 ≤ b) (be : b^3 = n) :
    let δ := realCut I hn b
    let a := min (D/δ) s
    let T := max b (1/u)
    ∃ i j : ℕ, Fintype.card (Screen.Tape n T) = 2^i ∧ Fintype.card (Second I) = 2^j ∧
      rare (n^91) (fun x : RandomPair I T =>
        (spent I T x i j:K) ≤ budget n a u ∧
        Outcome .five I (budget n a u) (sizeFive n δ u) (online I hn T x)) := by
  obtain ⟨i,j,a,c,w⟩ := gated_result I hn sp root avg rp ru nr bp be
  exact ⟨i,j,a,c,w.weaken fun x ok => ⟨ok.1,online_ok I hn _ x _ _ ok.2⟩⟩

end Spanning.Stage.Word
