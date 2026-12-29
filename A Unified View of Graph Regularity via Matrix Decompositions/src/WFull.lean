import WExact
namespace GraphRegularity.Machine
open Algorithmic Algorithmic.Arithmetic Algorithmic.Quad
variable {n k κ : ℕ} {A : MatrixQ n} {τ : ℚ} {q : OracleQ n}
variable [NeZero n]

def listPrice (n k κ U : ℕ) := n^2 * WL.lengthCost n k κ U + (n*n*(2*n+5)+n+1)
def fullWord (q : OracleQ n) (κ U : ℕ) (ha : WL.Sized k A) (ht : Cost.Bits k (τ:ℝ)) :=
  let v := WL.wordSeek q κ U ha ht (n^2) 1 le_rfl
  (v.out.getD (entries A),v.ticks+(n*n*(2*n+5)+n+1))

theorem fullMatch (U : ℕ) (ha : WL.Sized k A) (ht : Cost.Bits k (τ:ℝ))
    {Q : OracleR n} (hq : Match q Q) :
    let r := fullWord q κ U ha ht
    let D := (basisRule (explicitComplete n)).decompose Q κ (pack A) τ
    r.2 ≤ listPrice n k κ U ∧ r.1.len = D.len ∧
    (output r.1 = D ∨ r.1 = entries A) := by
  let v := WL.wordSeek q κ U ha ht (n^2) 1 le_rfl
  have e := Rule.fullEq (basisRule (explicitComplete n)) (pack A) τ Q κ
  rw [Fintype.card_fin,← first_basis A τ κ U hq (explicitComplete n),← v.exactOut] at e
  refine ⟨Nat.add_le_add_right v.within _,?_⟩
  change (v.out.getD (entries A)).len = _ ∧
    (output (v.out.getD (entries A)) = _ ∨ v.out.getD (entries A) = entries A)
  rw [← e]
  cases v.out
  · exact ⟨by simp [entries,exactList],Or.inr rfl⟩
  · exact ⟨rfl,Or.inl rfl⟩

theorem fullCorrect (U : ℕ) (ha : WL.Sized k A) (ht : Cost.Bits k (τ:ℝ))
    (hp : 0 < (τ:ℝ)) (hk : 0 < κ) (hq : CutGuarantee q κ) :
    let r := fullWord q κ U ha ht
    let D := output r.1
    r.2 ≤ listPrice n k κ U ∧ Valid D ∧ RatVec D.F ∧ RatVec (D.R (pack A)) ∧
    (∀ i, 0 < D.e i) ∧ 1 ≤ D.len ∧ D.len ≤ n^2 ∧
    D.Bounded (max (τ:ℝ) (norm₁ (pack A))) ∧
    (∀ C, |rect (D.R (pack A)) C| ≤ κ * (2*(τ:ℝ))) ∧
    pack A = full D.e D.F + D.R (pack A) := by
  obtain ⟨Q,h,g⟩ := promote hk hq
  obtain ⟨c,l,t⟩ := fullMatch (κ:=κ) U ha ht h
  have f := Algorithmic.guarantee (pack A) τ Q ((basisRule (explicitComplete n)).certificate Q κ)
    hp (Nat.cast_nonneg _) g
  rw [Fintype.card_fin] at f
  have a : RatVec (pack A) := fun p => RingHom.mem_fieldRange.mpr ⟨A p,rfl⟩
  intro r D
  refine ⟨c,recordValid _,sums (recordValid _),Arithmetic.residual a (recordValid _),?_,
    f.2.1.trans l.ge,l.le.trans f.2.2.1,?_,?_,Output.identity _ _⟩
  · unfold D r
    rcases t with t|t
    · rw [t]; exact f.1
    · rw [t]; simp [entries,output,pack]
  · unfold D r
    rcases t with t|t
    · rw [t]; exact f.2.2.2.1
    · rw [t]; exact fun i => (entries_mass A i).trans (le_max_right _ _)
  · unfold D r
    rcases t with t|t
    · rw [t]; exact f.2.2.2.2.1
    · rw [t,entries_R]; intro C
      simpa [rect] using (show (0:ℝ) ≤ κ * (2*(τ:ℝ)) by positivity)

theorem fullShort (U : ℕ) (ha : WL.Sized k A) (ht : Cost.Bits k (τ:ℝ))
    (hp : 0 < (τ:ℝ)) (hk : 0 < κ) (hq : CutGuarantee q κ)
    (vec : ∀ M : Mat (Fin n), VectorEstimate M)
    {d : Fin n → ℝ} {s : ℕ} {B : ℝ} (hs : 0 < s) (pr : Pseudo (pack A) d s B)
    (hb : B ≤ Real.sqrt s * τ / 2) :
    (fullWord q κ U ha ht).1.len ≤ 4*(L κ)^2*s := by
  obtain ⟨Q,h,g⟩ := promote hk hq
  rw [(fullMatch (κ:=κ) U ha ht h).2.1]
  exact Rule.short_list _ vec hk g hp hs pr hb

end GraphRegularity.Machine
