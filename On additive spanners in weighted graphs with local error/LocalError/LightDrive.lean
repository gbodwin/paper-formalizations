import LocalError.LightAction

namespace LocalError.Lamp
open SimpleGraph Finset Network Finish Ordered LocalError.Pairwise
variable {V : Type} [DecidableEq V] [Fintype V] {N : Network V} [DecidableRel N.G.Adj]
  {T I : Edges V} {C β g α : ℝ} {L : ℕ} {vs : List V} {w : Sym2 V → ℚ} {c : ℚ}

def phase (G : SimpleGraph V) [DecidableRel G.Adj] (vs : List V) (w : Sym2 V → ℚ)
    (c : ℚ) (I : Edges V) : History V :=
  let A := tasks G vs w
  let b := logSteps G vs w (Finish.read A) c (univ : Finset (V × V)).card univ I
  let slots := A.length*DP.scans (Fintype.card V) 0 + b.1.slots
  ⟨⟨{b.1 with slots := slots},0⟩,A.map (fun x => x.1.2),b.2⟩

theorem phase_spec (hv : ∀ v, v ∈ vs) (hw : ∀ e, (w e : ℝ) = N.w e)
    (ht : N.Connected T) (hi : T ⊆ I) (vi : N.Valid I)
    (rich : N.Rich I (N.mass T g) (N.weight T) C β)
    (hg : 0 ≤ g) (hC : 0 ≤ C) (hb0 : 0 ≤ β) (hb : β ≤ 1)
    (ha : 0 ≤ α) (ha' : α ≤ 1) (hL : 8 ≤ L*(2*α) ∨ (β = 0 ∧ L = 4)) (hc : (c:ℝ) = 4*β+4*α) :
    let K := (phase N.G vs w c I).result.output.edges
    N.Spans univ K (4*β+4*α) ∧
      α*C*N.weight K ≤ α*C*N.weight I + 3*(∑ x, N.mass T g x)^2 * ((L:ℝ)+1) := by
  let μ := N.mass T g
  let D := Finish.read (tasks N.G vs w)
  have hμ (x : V) : 0 ≤ μ x := hg.trans (N.mass_ge T g x)
  have act := action hv hw ht hg hC hb0 hb ha ha' hL hc (H := I)
  have aux (j : ℕ) (Q : Finset (V × V)) (hj : Q.card = j)
      (H : Edges V) (sub : I ⊆ H) (vh : N.Valid H)
      (u : ℝ) (hmin : ∀ z ∈ Q, u ≤ ((D z).peak:ℝ)) :
      let K := (dispatch N.G vs w D c j Q H).edges
      H ⊆ K ∧ N.Spans Q K (4*β+4*α) ∧
        α*C*N.weight K + 3*N.volume H μ L (2*α) u ≤
        α*C*N.weight H + 3*(∑ x, μ x)^2 * ((L:ℝ)+1) := by
    induction j generalizing Q H u with
    | zero =>
      have hz := card_eq_zero.mp hj
      subst Q
      refine ⟨Subset.rfl,⟨vh,by simp⟩,?_⟩
      simp only [dispatch]
      linarith [N.volume_bound H hμ L (2*α) u]
    | succ j ih =>
      obtain ⟨z,hz,hmin',hl⟩ := next_job hv D (P := Q) (by omega)
      let W := ((D z).peak:ℝ)
      let A := visit N.G vs w c H z (D z)
      obtain ⟨_,ka,va,hg',hpay⟩ := action hv hw ht hg hC hb0 hb ha ha' hL hc z
        (hi.trans sub) vh (rich.mono sub)
      obtain ⟨ak,sp,hb'⟩ := ih (Q.erase z) (by rw [card_erase_of_mem hz,hj];omega)
        A (sub.trans ka) va W (fun y hy => by unfold W; exact_mod_cast (hl y (mem_of_mem_erase hy)).1)
      dsimp only
      rw [dispatch]
      dsimp only
      rw [hmin']
      let K := (dispatch N.G vs w D c j (Q.erase z) A).edges
      change H ⊆ K ∧ N.Spans Q K _ ∧ α*C*N.weight K+_ ≤ _
      refine ⟨ka.trans ak,⟨sp.1,?_⟩,?_⟩
      · intro y hy
        by_cases e : y = z
        · subst y;exact hg'.mono ak
        exact sp.2 y (mem_erase.mpr ⟨e,hy⟩)
      have hmono := N.volume_mono (Subset.refl H) hμ L (show 0 ≤ 2*α by positivity) (hmin z hz)
      change α*C*N.weight A + 3*N.volume H μ L (2*α) W ≤
        α*C*N.weight H + 3*N.volume A μ L (2*α) W at hpay
      change α*C*N.weight K + 3*N.volume A μ L (2*α) W ≤ _ at hb'
      unfold W at *
      linarith only [hpay,hb',hmono]
  obtain ⟨_,hs,hh⟩ := aux _ univ rfl I Subset.rfl vi 0 (fun z _ => (act z hi vi rich).1)
  simp only [phase,(erase_steps ..).1]
  refine ⟨hs,?_⟩
  change α*C*N.weight (dispatch N.G vs w D c _ univ I).edges ≤ α*C*N.weight I + 3*(∑ x, μ x)^2 * ((L:ℝ)+1)
  linarith only [N.volume_nn I hμ L (2*α) 0,hh]
end LocalError.Lamp
