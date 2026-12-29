import SubsetFT.EmptySuffix
namespace SubsetFT.LeafCore
open Scale Select Review Uniform Rect
variable {n L : Nat} {p s t u v x : Fin n} {G : Rel n} {l R : Hit.V n}
variable {A : Type} [Zero A] [Add A] [LE A] [Scale A] {w : Cost n A}

/-- Either first branch may fail. The other still leads to every leaf. -/
theorem bypass (hs : s.val = 0) (hp : 3 ≤ p.val) (ht : p.val < t.val)
    (hx : x.val = 1 ∨ x.val = 2) :
    Walk (cut (graph p) (.vertex x)) (unit n) s t p.val := by
  cases n
  · omega
  rename_i n
  let z : Fin (n+1) := ⟨3,by omega⟩
  let y : Fin (n+1) := ⟨3-x.val,by omega⟩
  have first : Walk (cut (graph p) (.vertex x)) (unit (n+1)) s z 2 := by
    have a : cut (graph p) (.vertex x) s y := by
      simp only [cut,graph,up,live,ne_eq,Fin.ext_iff,y];omega
    have b : cut (graph p) (.vertex x) y z := by
      refine ⟨.inl (.inr (.inl ⟨?_,rfl⟩)),?_⟩ <;> simp only [live,ne_eq,Fin.ext_iff,y,z] <;> omega
    exact .step (.step .nil a) b
  have reach : ∀ i : Fin (n+1), 3 ≤ i.val → i.val ≤ p.val →
      Walk (cut (graph p) (.vertex x)) (unit (n+1)) s i (i.val-1) := by
    intro i
    induction i using Fin.induction with
    | zero => simp
    | succ i ih =>
      intro ge le
      by_cases eq : i.succ.val = 3
      · rw [show i.succ = z from Fin.ext eq]
        exact first
      have low : 3 ≤ i.castSucc.val := by simp only [Fin.val_castSucc,Fin.val_succ] at *;omega
      have upTo : i.castSucc.val < p.val := by simp only [Fin.val_castSucc,Fin.val_succ] at *;omega
      have e : cut (graph p) (.vertex x) i.castSucc i.succ := by
        refine ⟨.inl (.inr (.inr (.inl ⟨low,upTo,rfl⟩))),?_⟩
        simp only [live,ne_eq,Fin.ext_iff,Fin.val_castSucc,Fin.val_succ] at *
        omega
      rw [show i.succ.val-1 = i.castSucc.val-1 + 1 by simp only [Fin.val_castSucc,Fin.val_succ] at *;omega]
      exact .step (ih low (Nat.le_of_lt upTo)) e
  have last : cut (graph p) (.vertex x) p t :=
    ⟨.inl (.inr (.inr (.inr ⟨rfl,ht⟩))),by simp only [live,ne_eq,Fin.ext_iff];omega⟩
  have r := (reach p hp (Nat.le_refl _)).step last
  rwa [show (p.val-1)+unit (n+1) p t = p.val by simp only [unit];omega] at r

omit [LE A] [Scale A] in
theorem recost {a} {H : Rel n} (q : Walk H (unit n) s t a) :
    ∃ b, Walk H w s t b := by
  induction q with
  | nil => exact ⟨_,.nil⟩
  | step _ e ih => obtain ⟨_,r⟩ := ih;exact ⟨_,.step r e⟩

theorem intact (hs : s.val = 0) (hp : 3 ≤ p.val) (ht : p.val < t.val) :
    Walk (graph p) (unit n) s t p.val :=
  (bypass (x := ⟨1,by omega⟩) hs hp ht (.inl rfl)).mono (cutSub _ _)

/-- Fail the first step of the selected intact route, whichever way
ties were resolved. The failed optimum is long and x is far from t. -/
theorem relevant (hs : s.val = 0) (len : L+2 < p.val) (ht : p.val < t.val)
    (pos : Positive (graph p) w) :
    ∃ x k l, Pick (graph p) w s t k ∧ x ∈ s::k ∧ x ≠ s ∧ x ≠ t ∧
      ¬Within (graph p) (unit n) x t L ∧ ¬Within (graph p) (unit n) s t L ∧
      Walk (cut (graph p) (.vertex x)) (unit n) s t p.val ∧
      Pick (cut (graph p) (.vertex x)) w s t l := by
  obtain ⟨_,r⟩ := recost (w := w) (intact hs (by omega) ht)
  obtain ⟨k,h⟩ := existsPick pos r
  cases k with
  | nil => have := h.choose_spec.1.1;omega
  | cons x k =>
    have branch : x.val = 1 ∨ x.val = 2 := by
      have e := (tailPick h).1
      simp only [graph,up,Fin.ext_iff] at e
      omega
    have q := bypass hs (by omega) ht branch
    obtain ⟨_,u⟩ := recost (w := w) q
    obtain ⟨l,z⟩ := existsPick (G := cut (graph p) (.vertex x)) (w := w)
      (fun _ _ e => pos e.1) u
    refine ⟨x,x::k,l,h,by simp,by omega,by omega,?_,?_,q,z⟩
    · exact fun near => Nat.not_le_of_lt len (far (by omega) ht (by omega) near)
    · exact fun near => Nat.not_le_of_lt len (far (by omega) ht (by omega) near)

end SubsetFT.LeafCore
