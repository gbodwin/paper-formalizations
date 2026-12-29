import Prose
noncomputable section
set_option autoImplicit false
namespace BBW.Cycles.Undirected
variable {N : ℕ} {i j k : Level N}
def flat (d : ℝ) (x y : Node N 5) : ℝ := if x.1 = y.1 then t x.1 else d

theorem noFree {x y : Node N 5} (q : Walk U x y) :
    0 ≤ q.cost (flat 0) ∧ (q.cost (flat 0) = 0 → (x.2 = 0 ↔ y.2 = 0)) := by
  induction q with
  | nil => simp [Walk.cost]
  | @cons a b z e p ih =>
    have c0 (v : Fin 5) : pent.c v = 0 ↔ v = 0 := by revert v; decide
    rw [Walk.cost]
    unfold flat at *
    split
    · exact ⟨add_nonneg (tpos _).le ih.1,fun h => False.elim ((add_pos_of_pos_of_nonneg
        (tpos _) ih.1).ne' h)⟩
    next ne =>
      rw [zero_add]
      refine ⟨ih.1,fun h => Iff.trans ?_ (ih.2 h)⟩
      rcases e with (⟨eq,_⟩|⟨_,eq⟩)|⟨_,(⟨eq,_⟩|⟨_,eq⟩)⟩
      · exact (ne eq).elim
      · rw [← eq,c0]
      · exact (ne eq.symm).elim
      · rw [← eq,c0]

theorem detour (h : Next i j) (l : Next j k) (d : ℝ) (small : 2*d < 5*t k) :
    ∃ q : Path U (i,0) (j,pent.r (pent.r (pent.c 0))),
    q.val.cost (flat d) < (blue pent True h 0).val.cost (flat d) := by
  have a : i < j := by change i.val < j.val; unfold Next at h; omega
  have b : j < k := by change j.val < k.val; unfold Next at l; omega
  have e1 : U (i,0) (j,0) := cross (S := pent) h 0
  have e2 : U (j,0) (k,0) := cross (S := pent) l 0
  have e3 : U (k,0) (k,4) := symm (horiz (S := pent) k 4)
  have e4 : U (k,4) (j,2) := symm (cross (S := pent) l 2)
  let p := Walk.cons e1 (.cons e2 (.cons e3 (.cons e4 (.nil _))))
  have nd : p.nodes.Nodup := by
    simp [p,Walk.nodes,a.ne,b.ne,(a.trans b).ne,b.ne']
  refine ⟨⟨p,nd⟩,?_⟩
  simp [blue,p,Walk.cost,flat,a.ne,b.ne,b.ne']
  linarith [ratio l]

theorem large {d a : ℝ} (h : Next i j) (x : Fin 5) (ha : 1 < a)
    (hd : t j ≤ (a-1)*d) :
    (red pent True h x).val.cost (flat d) ≤ a * (blue pent True h x).val.cost (flat d) := by
  have lt : i < j := by change i.val < j.val; unfold Next at h; omega
  simp [red,blue,Walk.cost,flat,lt.ne]
  linarith [ratio h,mul_pos (sub_pos.mpr ha) (tpos j)]
end BBW.Cycles.Undirected

namespace BBW.Grid
variable {L : ℕ} {h : Weight (V L)} {α β : ℝ}
theorem heavy (hp : Positive E h) (ha : 1 < α) (hb : 1 < β)
    (s : TwoSided E (g α) h β α) (lo : Least E h 1) (hl : 0 < L) :
    let i := Fin.last L
    ∃ t : ℕ, t < L ∧
    (β^L/(2*(L:ℝ)) ≤ h (i,atIx L t) (i,atIx L (t+1)) ∨
     β^L/(2*(L:ℝ)) ≤ h (atIx L (t+1),i) (atIx L t,i)) := by
  let i := Fin.last L
  let A := β^L/(2*(L:ℝ))
  dsimp only
  by_contra! bad
  have aux (n : ℕ) (hn : n ≤ L) :
      row h i n + column h i n ≤ 2*(n:ℝ)*A ∧
      (0 < n → row h i n + column h i n < 2*(n:ℝ)*A) := by
    induction n with
    | zero => simp [row,column]
    | succ n ih =>
      have l := (ih (by omega)).1
      have t : h (i,atIx L n) (i,atIx L (n+1)) < A := (bad n hn).1
      have u : h (atIx L (n+1),i) (atIx L n,i) < A := (bad n hn).2
      rw [row,column,Nat.cast_succ]
      constructor
      · linarith
      · intro _; linarith
  have t := (aux L le_rfl).2 hl
  have z : β^L ≤ row h i L + column h i L := lemma53 hp ha hb s lo hl
  have p : 0 < 2*(L:ℝ) := by positivity
  unfold A at t
  rw [mul_div_cancel₀ _ p.ne'] at t
  exact z.not_gt t
end BBW.Grid
