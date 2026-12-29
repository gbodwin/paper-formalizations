import Oracle.Witness

namespace Oracle
open SimpleGraph Finset Classical
noncomputable section

/-- Claim 26 with the usual sampling range, including a uniform constant. -/
theorem ranged26 {V : Type} [Fintype V] {D s : ℕ} {G : SimpleGraph V}
    (c : G.Connected) (bd : Bound G D) (p : 0 < D) (ps : 0 < s)
    (sn : s ≤ Fintype.card V) {A : Finset V} (ok : Safe G s A ∅) (a : V) :
    s*(cell G A a).card ≤ 3*Fintype.card V*D^2 := by
  have small (w) : (cluster G A w).card ≤ Fintype.card V/s :=
    (Nat.le_div_iff_mul_le ps).mpr (by rw [mul_comm]; exact ok w (notMem_empty _))
  apply (Nat.mul_le_mul_left s (claim26 c bd small a)).trans
  have b : D ≤ D^2 := Nat.le_self_pow (by decide) _
  have l := Nat.mul_le_mul sn b
  have t := Nat.mul_le_mul_right (D^2) (Nat.mul_div_le (Fintype.card V) s)
  nlinarith [Nat.le_mul_of_pos_right s p]

/-- An infinite family for the large parameter in the printed proof of 21.
Here n=m², D=n−1 and s=mD². The ratio |C(a)|s/(nD²) is exactly m. -/
theorem large_parameter (m : ℕ) (hm : 2 ≤ m) :
    let n := m^2
    let D := n-1
    let s := m*D^2
    let G : SimpleGraph (Fin n) := ⊤
    let A : Finset (Fin n) := univ
    G.Connected ∧ Bound G D ∧ ¬Bound G (D-1) ∧ 0 < n*D^2 ∧
    A.card ≤ s ∧ Safe G s A ∅ ∧
    ∃ a ∈ A, (cell G A a).card*s = m*(n*D^2) := by
  intro n D s G A
  have big : 4 ≤ n := by unfold n; nlinarith
  have dp : 0 < D := by unfold D; omega
  let a : Fin n := ⟨0,by omega⟩
  let _ : Nonempty (Fin n) := ⟨a⟩
  have card (v : Fin n) : (univ.erase v).card = D := by simp [D]
  have c : G.Connected := by
    refine ⟨fun u v => ?_⟩
    by_cases e : u = v
    · exact e ▸ Reachable.refl _
    exact ((top_adj _ _).mpr e).reachable
  have bd : Bound G D := by
    intro v Y h
    have sub : Y ⊆ univ.erase v := fun x hx => mem_erase.mpr ⟨(h x hx).ne.symm,mem_univ _⟩
    exact (card_le_card sub).trans (card v).le
  have exactD : ¬Bound G (D-1) := by
    intro h
    have l := h a (univ.erase a) (fun x hx => (top_adj _ _).mpr (mem_erase.mp hx).1.symm)
    rw [card] at l; omega
  have safe : Safe G s A ∅ := by
    intro w _
    have e : cluster G A w = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      exact fun x hx => (lt_irrefl _) ((mem_filter.mp hx).2 w (mem_univ _))
    simp [e]
  have full : cell G A a = univ := by
    apply eq_univ_of_forall
    intro v
    have d : G.dist a v ≤ 1 := by
      by_cases eq : a = v
      · rw [eq,dist_self]; decide
      exact (dist_top_of_ne eq).le
    exact mem_filter.mpr ⟨mem_univ _,fun _ _ => by omega⟩
  refine ⟨c,bd,exactD,by positivity,?_,safe,a,mem_univ _,?_⟩
  · simp only [A,card_univ,Fintype.card_fin,s]
    have b : D ≤ D^2 := Nat.le_self_pow (by decide) _
    have r : D+1 = n := by unfold D; omega
    nlinarith
  · rw [full,card_univ,Fintype.card_fin]
    unfold s; ring

end
end Oracle
