import Wide
set_option autoImplicit false
open Hierarchy Hierarchy.Upper Hierarchy.Upper.Promote
open scoped Classical
noncomputable section
namespace Wide36
variable {V : Type} {G S : SimpleGraph V} {K R M : ℕ}

/-- The output is chosen before epsilon. The second disjunct uses only scale four. -/
def Range (G S : SimpleGraph V) (K M : ℕ) :=
  ∀ ε : ℝ, 0 < ε → ε ≤ K → ((4*(K:ℝ)+242)/ε ≤ M ∨ 24 ≤ ε) →
    Mixed36.Meets G S K 6712 ε

theorem narrower (h : Range G S K M) (r : R ≤ M) : Range G S K R := by
  intro ε hp he a
  exact h ε hp he (a.imp_left (fun t => t.trans (Nat.cast_le.mpr r)))

theorem graph {U W : Graph V} (T : Layers U W K M 1 2) (hk : 2 ≤ K) (hm : 4 ≤ M) :
    Range U.simple W.simple K M := by
  intro ε hp he hr
  refine ⟨T.sub,?_⟩
  intro x y xy
  have w := ((shortest_iff (G := U)).mpr ⟨xy,rfl⟩).1
  obtain ⟨e,⟨_,p,l⟩,b⟩ := walk T hk hm hp he hr w
  obtain ⟨v,hv⟩ := toMathlib (G := W.simple) p
  have d := (SimpleGraph.dist_le v).trans (hv.trans_le l)
  refine ⟨⟨v⟩,?_⟩
  have z := (Nat.cast_le (α := ℝ)).mpr d
  rw [Nat.cast_add] at z
  linarith only [z,b]

/-- One deterministic witness and a separate family of sampled witnesses. -/
def Budget (K M : ℕ) (Z : ℕ → ℝ)
    (P : {V : Type} → SimpleGraph V → SimpleGraph V → Prop) :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V), 0 < Fintype.card V →
    (∃ S : SimpleGraph V, P G S ∧
      (S.edgeFinset.card:ℝ) ≤ (2*(K:ℝ)+10)*Z (Fintype.card V)) ∧
    (∃ S : History V → SimpleGraph V, (∀ s, P G (S s)) ∧
      chain (Promote.schedule (Fintype.card V) K M) K (fun s => ((S s).edgeFinset.card:ℝ)) ≤
        (K+2:ℝ)*Fintype.card V + (K+6:ℝ)*Z (Fintype.card V))

theorem direct (hk : 2 ≤ K) (hm : 4 ≤ M) :
    Budget K M (fun n => sizeTerm n K M)
      (fun G S => LongGuarantee G S K M ∧ Range G S K M) := by
  intro V inst G hn
  constructor
  · obtain ⟨D,c,⟨T⟩⟩ := construct (input G) hn (by omega : 1 ≤ K) M
    exact ⟨_,⟨T.longGuarantee hk hm, graph T hk hm⟩,
      (Nat.cast_le.mpr ((edges _ _).trans c)).trans (size_coarse hn K M)⟩
  choose D cost fit using fun s => Promote.assemble (input G) s hk M
  refine ⟨fun s => (subgraph (input G) (D s)).simple,
    fun s => ⟨(fit s).some.longGuarantee hk hm,graph (fit s).some hk hm⟩,?_⟩
  apply le_trans _ (expected_bill (input G) hn hk M)
  apply Promote.compare _ (rate_ok hn (by unfold sizeTerm; positivity) M)
  intro s
  exact Nat.cast_le.mpr ((edges _ _).trans (cost s))

theorem fixed (hk : 2 ≤ K) (hr : 4 ≤ R) :
    Budget K R (fun n => sizeTerm n K R)
      (fun G S => LongGuarantee G S K R ∧
        Review36.Covers G S K R (Peel.coefficient K) (FullBlock.rate K R) ∧
        Range G S K R) := by
  intro V inst G hn
  obtain ⟨⟨S,⟨a,b⟩,c⟩,⟨D,h,t⟩⟩ := direct hk hr V G hn
  exact ⟨⟨S,⟨a,Review36.read_fixed hk a,b⟩,c⟩,⟨D,
    fun s => ⟨(h s).1,Review36.read_fixed hk (h s).1,(h s).2⟩,t⟩⟩

theorem uniform (hk : 2 ≤ K) (hr : 4 ≤ R) :
    Budget K (radius R) (fun n => 3*sizeTerm n K R)
      (fun G S => Review36.Covers G S K R (Peel.coefficient K) (Peel.coefficient K) ∧
        Range G S K R) := by
  intro V inst G hn
  have le : R ≤ radius R := by unfold radius;omega
  obtain ⟨⟨S,⟨a,b⟩,c⟩,⟨D,h,t⟩⟩ := direct hk (hr.trans le) V G hn
  have read {S : SimpleGraph V} (g : LongGuarantee G S K (radius R)) :=
    Review36.read_uniform hk g.short (g.short.extended hk hr)
  refine ⟨⟨S,⟨read a,narrower b le⟩,c.trans ?_⟩,⟨D,
    fun s => ⟨read (h s).1,narrower (h s).2 le⟩,t.trans ?_⟩⟩
  · exact mul_le_mul_of_nonneg_left (radius_size hk _ _) (by positivity)
  · exact add_le_add_right (mul_le_mul_of_nonneg_left (radius_size hk _ _) (by positivity)) _
end Wide36
end
