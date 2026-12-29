import SubsetFT.Paper23
import SubsetFT.Paper14
import SubsetFT.Lower
namespace SubsetFT.LeafCore
open Scale Select Review Uniform Rect
variable {n L : Nat} {p s t u v x : Fin n} {G : Rel n} {l R : Hit.V n}
variable {A : Type} [Zero A] [Add A] [LE A] [Scale A] {w : Cost n A}

/-- No internal vertex on a simple route can have just one neighbour.
This applies even after deleting vertices and breaking ties. -/
theorem avoid (pos : Positive G w) (leaf : ∀ i j, G i x → G x j → i = j)
    (hs : s ≠ x) (ht : t ≠ x) (q : Pick G w s t l) : x ∉ s::l := by
  induction l generalizing s with
  | nil => simpa using Ne.symm hs
  | cons y l ih =>
    obtain ⟨e,r⟩ := tailPick q
    have ne : y ≠ x := by
      rintro rfl
      cases l with
      | nil => exact ht r.choose_spec.1.1.symm
      | cons z l =>
        have eq := leaf _ _ e (tailPick r).1
        exact (List.nodup_cons.mp (nodup pos q)).1 (by simp [eq])
    exact fun h => (List.mem_cons.mp h).elim (Ne.symm hs) (ih ne r)

/-- ICALP line 680. Even the union of *all* selected W × W routes
(including intact and off-path queries) omits every nonterminal leaf. -/
theorem omitted (pos : Positive G w) (leaf : ∀ i j, G i x → G x j → i = j)
    (miss : x ∉ R) (h : Draw.preserved G w R u v) : u ≠ x ∧ v ≠ x := by
  have one : ∀ {i j}, Draw.Full G w R i j → i ≠ x ∧ j ≠ x := by
    rintro i j ⟨a,b,f,m,ha,hb,_,q,c,d,eq⟩
    have no := avoid (G := cut G f) (w := w) (fun _ _ e => pos e.1)
      (fun i j e g => leaf i j e.1 g.1) (fun e => miss (e ▸ ha)) (fun e => miss (e ▸ hb)) q
    rw [eq] at no
    exact ⟨fun e => no (by simp [e]),fun e => no (by simp [e])⟩
  exact h.elim one (fun e => (one e).symm)

/-- The undirected union in Paper14 is itself a valid subset VFT
preserver. In particular the missing tree cannot be inferred from VFT. -/
theorem valid (pos : Positive G w) (mode : Regime false G w)
    (pr : projects G (unit n) w) (W : Hit.V n) :
    Preserves G (Draw.preserved G w W) (unit n) (productPairs W W) (single false true) := by
  have eq : Draw.preserved G w W = Chosen false G w W W := by
    funext i j
    apply propext
    have same : ∀ i j, Draw.Full G w W i j ↔ Used G w W W i j := by
      have f : single false true (n:=n) = single true true := by
        funext a; cases a <;> simp [single]
      simp only [Draw.Full,Used,f]
      intro a b
      trivial
    simp [Draw.preserved,Chosen,same]
  have f : single false true (n:=n) = single true true := by
    funext a; cases a <;> simp [single]
  rw [eq,f]
  exact (projected pos mode pr W W).2

end SubsetFT.LeafCore
