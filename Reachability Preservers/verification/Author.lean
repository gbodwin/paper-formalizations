import ReachabilityPreservers
namespace Author
open ReachabilityPreservers
variable {n : ℕ}
abbrev Edges (n : ℕ) := Finset (Fin n × Fin n)
def path (G : Edges n) := Relation.ReflTransGen (fun u v => (u,v) ∈ G)
def valid (G P J : Edges n) :=
  J ⊆ G ∧ ∀ p ∈ P, (path G p.1 p.2 ↔ path J p.1 p.2)

theorem iff_preserves (G P J : Edges n) : valid G P J ↔ Preserves G J P :=
  ⟨fun h => ⟨h.1,fun p u => (h.2 p u).mp⟩,
    fun h => ⟨h.1,fun p u => ⟨h.2 p u,liftReach h.1⟩⟩⟩

def constant (b c : ℕ) :=
  let h := 3*b
  let u := 6*(c+6)+24+16*(4*(h+1))*4
  let k := (24*u)^b*((8*h)^h*2^h+h^h)
  let a := k + (3*(c+7))^b*(2*b)^(2*b)
  128^b * (15^b*(a + b^b))^7

def outcomes [Nonempty (Fin n)] (f : Short.Oracle) (G P : Edges n) (b c : ℕ) :=
  Joint.law G P c (Rounding.smallLaw G P (Network.Layer.tables f G)
    (MDGC.family (MDGC.Sparse.service f G (3*b)) (3*b)) c)

def bad (G P : Edges n) (b c : ℕ) (J : Edges n) :=
  ∃ A : Edges n, valid G P A ∧
    constant b c * n^(4*b+7) * A.card^(7*b) < J.card^(7*b)

open scoped Classical in
theorem tail [Nonempty (Fin n)] (f : Short.Oracle) (G P : Edges n)
    (hn : 2 ≤ n) (b c : ℕ) (hb : 0 < b) :
    let Z := outcomes f G P b c
    0 < Z.card ∧ (∀ J ∈ Z, valid G P J) ∧
      n^c * (Z.filter (bad G P b c)).card ≤ Z.card := by
  obtain ⟨H,h⟩ := opt_exists G P
  have v := Network.Layer.combined f (by simpa only [Fintype.card_fin] using hn) hb c h
  rw [Fintype.card_fin] at v
  refine ⟨v.1,fun J m => (iff_preserves G P J).mpr (v.2.1 J m),?_⟩
  apply le_trans _ v.2.2
  apply Nat.mul_le_mul_left
  apply Multiset.card_le_card
  apply Multiset.monotone_filter_right
  rintro J ⟨A,g,e⟩
  exact lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
    (h.2 A ((iff_preserves G P A).mp g)) _)) e

open scoped Classical in
theorem without_proposals (G P : Edges n) (hn : 2 ≤ n) (b c : ℕ) (hb : 0 < b) (hc : 0 < c) :
    letI : Nonempty (Fin n) := ⟨⟨0,by omega⟩⟩
    let Z := outcomes (fun _ _ _ _ _ _ => 0) G P b c
    (∀ J ∈ Z, valid G P J) ∧ n^c * (Z.filter (bad G P b c)).card ≤ Z.card ∧
    ∃ J ∈ Z, ∀ A, valid G P A →
      J.card^(7*b) ≤ constant b c * n^(4*b+7) * A.card^(7*b) := by
  let : Nonempty (Fin n) := ⟨⟨0,by omega⟩⟩
  let Z := outcomes (fun _ _ _ _ _ _ => 0) G P b c
  obtain ⟨pos,all,bd⟩ := tail (fun _ _ _ _ _ _ => 0) G P hn b c hb
  refine ⟨all,bd,?_⟩
  by_contra! no
  have eq : Z.filter (bad G P b c) = Z := Multiset.filter_eq_self.mpr (fun J m => no J m)
  change n^c * (Z.filter (bad G P b c)).card ≤ Z.card at bd
  rw [eq] at bd
  have w := hn.trans (Nat.le_self_pow hc.ne' n)
  have e := (Nat.mul_le_mul_right Z.card w).trans bd
  change 0 < Z.card at pos
  omega

end Author
#print axioms Author.tail
#print axioms Author.without_proposals
