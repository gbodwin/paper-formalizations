import TokenProof.Tuple
import Extension.Missing
open Finset SimpleGraph Amplification Amplification.Product
open scoped Classical
namespace TokenProof
noncomputable section
variable {V R B : Type} {G : SimpleGraph V} {T : Finset V} {a h k : ℕ}

structure Ownership (G : SimpleGraph V) {T : Finset V} (f g : R → T) (B : Type) where
  edge : R → B → Sym2 V
  tag : R → Bool
  distinct : ∀ r b t c, edge r b = edge t c → tag r = tag t → r = t ∧ b = c
  owned : ∀ r b, Requires G (f r).val (g r).val (edge r b)

variable [Fintype R] {f g : R → T} (P : Plan f g a h k)
  (D : Ownership G f g B)
def demand (hk : 0 < k) (z : UnitToken T a h k) :=
  (first hk z.1,last hk (terminal P z))
def requests (hk : 0 < k) := univ.image (demand P hk)

def charge (i : Fin k) (z : UnitToken T a h k) (b : B) :=
  (Sym2.map (lift z.1 (terminal P z) i) (D.edge (record P z i) b),D.tag (record P z i))

omit [Fintype R] in
lemma base (z : UnitToken T a h k) (i : Fin k) (b : B) :
    Requires G (vec z.1 i) (vec (terminal P z) i) (D.edge (record P z i) b) := by
  have t := D.owned (record P z i) b
  rw [(links P z i).1,(links P z i).2.1] at t
  exact t

omit [Fintype R] in
lemma decode {i j : Fin k} {z u : UnitToken T a h k} {b c : B}
    (eq : charge P D i z b = charge P D j u c) :
    i = j ∧ P.move i z = P.move i u ∧ b = c := by
  obtain ⟨e,d,ct⟩ := copied_equal (congrArg Prod.fst eq)
  subst j
  obtain ⟨rfl',e'⟩ := D.distinct _ _ _ _ d (congrArg Prod.snd eq)
  refine ⟨rfl,Prod.ext rfl' ?_,e'⟩
  rw [(links P z i).2.2,(links P u i).2.2]
  exact funext fun j => ct _ j.property j.property

variable [Fintype B]

omit [Fintype R] in
theorem congestion (l : UnitToken T a h k → Fin k)
    (y : Sym2 (Node T k) × Bool) :
    (fib (fun p : UnitToken T a h k × B => charge P D (l p.1) p.1 p.2) y).card ≤
      load h (k+k-1) := by
  let A := fib (fun p : UnitToken T a h k × B => charge P D (l p.1) p.1 p.2) y
  change A.card ≤ _
  by_cases hA : A.Nonempty
  · obtain ⟨p,hp⟩ := hA
    have recov (q) (hq : q ∈ A) := decode P D ((mem.mp hp).trans (mem.mp hq).symm)
    apply le_trans _ (((P.spread (l p.1) (P.move (l p.1) p.1)).2).trans
      (mono (show k+(l p.1).val ≤ k+k-1 by omega)))
    apply card_le_card_of_injOn Prod.fst
    · intro q hq; exact mem.mpr (recov q hq).2.1.symm
    · intro q hq t ht eq
      exact Prod.ext eq ((recov q hq).2.2.symm.trans (recov t ht).2.2)
  · simp [not_nonempty_iff_eq_empty.mp hA]

variable [Fintype V]
omit [Fintype R] in
theorem account (l : UnitToken T a h k → Fin k)
    (H : SimpleGraph (Node T k)) (paid : ∀ z b, (charge P D (l z) z b).1 ∈ H.edgeSet) :
    T.card^k*(load h k*a)*Fintype.card B ≤ load h (k+k-1)*(H.edgeFinset.card*2) := by
  let c (q : UnitToken T a h k × B) := charge P D (l q.1) q.1 q.2
  have sub : univ.image c ⊆ H.edgeFinset ×ˢ (univ : Finset Bool) := by
    intro y hy
    obtain ⟨x,_,rfl⟩ := mem_image.mp hy
    exact mem_product.mpr ⟨mem_edgeFinset.mpr (paid _ _),mem_univ _⟩
  have ub := card_le_card sub
  rw [card_product,card_univ,Fintype.card_bool] at ub
  apply le_trans _ (Nat.mul_le_mul_left _ ub)
  have eq : T.card^k*(load h k*a)*Fintype.card B =
      (univ : Finset (UnitToken T a h k × B)).card := by simp [UnitToken]
  rw [eq]
  apply card_le_mul_card_image
  intro y _
  apply le_trans _ (congestion P D l y)
  apply card_le_card
  intro x hx
  exact mem.mpr (mem_filter.mp hx).2
end
end TokenProof
