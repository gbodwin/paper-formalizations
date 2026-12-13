import OnlineReachabilityPreservers.RowBandFlat

/-! A one-sided criterion for the indexed and distinct-path readings
of Lemma 23 at the averages of the output. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.RowBand
open Finset Comparison
local notation "Before" => SourceAudit.BeforeIn
variable {k C : ℕ}

/-- The statement applies when p distinct nonempty paths are feasible on n vertices. -/
def Literal (k C : ℕ) : Prop :=
  ∀ ⦃n p : ℕ⦄, 0 < n → 0 < p → (∃ x : Family n p, LiteralHalf k x) →
    ∃ M, HalfMaximum n p k M ∧
      ∃ v ≤ n, ∃ q ≤ p, ∃ rows : Family v q, LiteralHalf k rows ∧
        M ≤ C * mass rows ∧ mass rows ≤ M ∧ listOutputAverageCaps rows

def Indexed (k C : ℕ) : Prop :=
  ∀ ⦃n p : ℕ⦄, 0 < n → 0 < p →
    ∃ rows : Family n p, (∀ i, (rows i).Nodup) ∧ HalfBridgeFree (Before rows) k ∧
      (∀ other : Family n p, (∀ i, (other i).Nodup) → HalfBridgeFree (Before other) k →
        mass other ≤ mass rows) ∧ Clean n p k (mass rows) C

/-- No extremality or degree hypothesis. The desired equal-length family
may use fewer paths and vertices and may repeat paths. -/
def Test (k C : ℕ) : Prop :=
  ∀ ⦃n p : ℕ⦄ (rows : Family n p), (∀ i, (rows i).Nodup) →
    HalfBridgeFree (Before rows) k → 0 < mass rows → Flat n p k (mass rows) C

theorem Indexed.test (h : Indexed k C) : Test k (4*C) := by
  intro n p rows nd ok pos
  obtain ⟨⟨i,z⟩,_⟩ := card_pos.mp ((pieceIncidences_card nd univ).symm ▸
    (show 0 < ∑ i, (rows i).length from pos))
  obtain ⟨maximizer,_,_,top,clean⟩ :=
    h (Nat.zero_lt_of_lt z.isLt) (Nat.zero_lt_of_lt i.isLt)
  have le := top rows nd ok
  obtain ⟨a,ha,b,hb,m,pb,pm,low,flat⟩ := clean.flat (pos.trans_le le)
  exact ⟨a,ha,b,hb,m,pb,pm,le.trans low,flat⟩

theorem Literal.test (h : Literal k C) (two : 2 ≤ k) :
    Test k (max 2 (2*(4*C))) := by
  intro n p rows nd ok pos
  obtain ⟨⟨i,z⟩,_⟩ := card_pos.mp ((pieceIncidences_card nd univ).symm ▸
    (show 0 < ∑ i, (rows i).length from pos))
  have hn := Nat.zero_lt_of_lt z.isLt
  have hp := Nat.zero_lt_of_lt i.isLt
  by_cases low : mass rows ≤ 2*p
  · refine ⟨1,hn,p,le_rfl,1,hp,by decide,?_,fun _ => [0],fun _ => by simp,?_,fun _ => rfl⟩
    · rw [mul_one]
      exact low.trans (Nat.mul_le_mul_right _ (le_max_left ..))
    intro d _ b
    exact (listBefore_ne b.riverStep (Subsingleton.elim _ _)).elim
  obtain ⟨q,qp,kept,inj,valid,allowed,under⟩ := distinctPaths_within_budget two true rows nd ok
  change mass rows ≤ mass kept + p at under
  have pq : 0 < q := by
    by_contra! empty
    have : mass kept = 0 := by simp [mass,show q = 0 by omega]
    omega
  have fit : LiteralHalf k kept :=
    ⟨inj,fun j => ⟨List.length_pos_iff.mp (by have := (valid j).2; omega),(valid j).1⟩,allowed⟩
  obtain ⟨M,top,v,hv,s,hs,out,lit,lower,upper,caps⟩ := h hn pq ⟨kept,fit⟩
  have le := top.2 kept fit
  have clean : Clean n q k M C := ⟨v,hv,s,hs,out,fun j => (lit.2.1 j).2,lit.2.2,lower,upper,caps⟩
  obtain ⟨a,ha,b,hb,m,pb,pm,keep,flat⟩ := clean.flat (by omega)
  refine ⟨a,ha,b,hb.trans qp,m,pb,pm,?_,flat⟩
  have twice : mass rows ≤ 2 * M := by omega
  refine twice.trans ((Nat.mul_le_mul_left _ keep).trans ?_)
  rw [← mul_assoc]
  exact Nat.mul_le_mul_right _ (le_max_right ..)

theorem Test.indexed (h : Test k C) (lo : 6 ≤ k) (hi : k ≤ 8) :
    Indexed k (max 2 C * loss k 1) := by
  intro n p hn hp
  obtain ⟨rows,nd,ok,top,dense,long⟩ := localOrderExtremal_isDense n p k true hn hp
  exact ⟨rows,nd,ok,top,(h rows nd ok (hn.trans_le dense)).clean long (hn.trans_le dense) lo hi⟩

theorem Test.literal (h : Test k C) (lo : 6 ≤ k) (hi : k ≤ 8) :
    Literal k (18*(max 2 C * loss k 1)) := by
  intro n p hn hp feasible
  obtain ⟨M,top,dense,long⟩ := half_exists hp feasible
  obtain ⟨rows,lit,rfl⟩ := top.1
  have two : 2 ≤ k := by omega
  have bound := distinctPathCount_le_square rows lit.1 (fun i => (lit.2.1 i).1)
    (fun i => (lit.2.1 i).2) two lit.2.2
  have flat := h rows (fun j => (lit.2.1 j).2) lit.2.2 (hn.trans_le dense)
  obtain ⟨v,hv,q,hq,out,inj,ne,nd,ok,lower,upper,caps⟩ :=
    regularization_list_output_average_distinct_of_indexed_budget (half := true)
      two hn hp dense long bound (flat.clean long (hn.trans_le dense) lo hi)
  exact ⟨_,top,v,hv,q,hq,out,⟨inj,fun j => ⟨ne j,nd j⟩,ok⟩,lower,upper,caps⟩

theorem literal_iff_test (lo : 6 ≤ k) (hi : k ≤ 8) :
    (∃ C, Literal k C) ↔ ∃ C, Test k C :=
  ⟨fun ⟨_,h⟩ => ⟨_,h.test (by omega)⟩,fun ⟨_,h⟩ => ⟨_,h.literal lo hi⟩⟩

theorem indexed_iff_test (lo : 6 ≤ k) (hi : k ≤ 8) :
    (∃ C, Indexed k C) ↔ ∃ C, Test k C :=
  ⟨fun ⟨_,h⟩ => ⟨_,h.test⟩,fun ⟨_,h⟩ => ⟨_,h.indexed lo hi⟩⟩

end OnlineReachabilityPreservers.RowBand
