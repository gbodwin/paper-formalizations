import OptimalInner.InnerBounds

/-! Shared tree edges and the upper bound on private edges of an inner
critical walk, Lemma 6.7(2). A different leaf with the same parent
exists in every matched block. -/
namespace OptimalInner.Tree

theorem bottom {S i : ℕ} (l : ℕ) (hi : i < 2*S) :
    climb S (leaf l) i = (0,l,i) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [climb,ih (by omega)]
    simp [up,span,hi.ne]

theorem merge {S l l' i : ℕ} (hs : 0 < S) (eq : l/2 = l'/2) (hi : 2*S ≤ i) :
    climb S (leaf l) i = climb S (leaf l') i := by
  induction i,hi using Nat.le_induction with
  | base =>
    have lt : 2*S-1 < 2*S := by omega
    have pos : 2*S-1+1 = 2*S := by omega
    calc
      _ = up S (0,l,2*S-1) := by rw [← bottom l lt,← climb,Nat.succ_eq_add_one,pos]
      _ = up S (0,l',2*S-1) := by simp [up,span,pos,eq]
      _ = _ := by rw [← bottom l' lt,← climb,Nat.succ_eq_add_one,pos]
  | succ i _ ih => rw [climb,climb,ih]
end OptimalInner.Tree

namespace OptimalInner.Attach
open Core Site

variable {m ν f d : ℕ}

theorem sibling (h : Size m ν f d) (j : Fin ν) :
    ∃ u : Fin ν, u ≠ j ∧ j.val/2 = u.val/2 := by
  have even : ν = 2^(d-1)*2 := by
    rw [← pow_succ,Nat.sub_add_cancel h.dpos,h.power]
  by_cases parity : j.val%2 = 0
  · exact ⟨⟨j.val+1,by omega⟩,by intro eq; have := congrArg Fin.val eq; simp at this,by
      simp only; omega⟩
  · exact ⟨⟨j.val-1,by omega⟩,by intro eq; have := congrArg Fin.val eq; simp only at this; omega,
      by simp only; omega⟩

def Leg (a : Idx m) (i j : Fin ν) (f d : ℕ) (π : ℕ → Site m ν) :=
  Runs (Edge f d) π (length m ν f d) ∧
    π 0 = branch (src a i) (Tree.root d) ∧
    π (length m ν f d) = branch (dst a j) (Tree.root d)

def Exclusive (a : Idx m) (i j : Fin ν) (f d : ℕ) (π : ℕ → Site m ν) (k : ℕ) :=
  ∀ (b : Idx m) (u v : Fin ν) (σ : ℕ → Site m ν), Leg b u v f d σ →
    ∀ l < length m ν f d, ({π k,π (k+1)} : Finset (Site m ν)) = {σ l,σ (l+1)} →
      a = b ∧ i = u ∧ j = v

noncomputable def distinctSteps (a : Idx m) (i j : Fin ν) (f d : ℕ) (π : ℕ → Site m ν) := by
  classical
  exact (Finset.range (length m ν f d)).filter (Exclusive a i j f d π)

variable {a : Idx m} {i j : Fin ν} {π : ℕ → Site m ν}

theorem private_lower (h : Size m ν f d) (w : Leg a i j f d π) :
    f ≤ (distinctSteps a i j f d π).card := by
  classical
  let T := (Finset.range f).image (fun t => D m ν d+t)
  have sub : T ⊆ distinctSteps a i j f d π := by
    intro k hk
    obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hk
    have lt := Finset.mem_range.mp ht
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by unfold length; omega),?_⟩
    intro b u v σ run l hl eq
    let e : EdgeId m ν f := ((a,i,j),⟨t,lt⟩)
    have core : ({π (D m ν d+t),π (D m ν d+t+1)} : Finset (Site m ν)) = corePair e :=
      core_at h w.1 w.2.1 w.2.2 le_rfl ⟨t,lt⟩
    have id := (claim_A_10 h run.1 run.2.1 run.2.2 le_rfl e hl (eq.symm.trans core)).1
    exact ⟨(Prod.mk.inj id).1,Prod.mk.inj (Prod.mk.inj id).2⟩
  have num : T.card = f := by
    unfold T
    rw [Finset.card_image_of_injective _ (fun _ _ eq => Nat.add_left_cancel eq),Finset.card_range]
  exact num.ge.trans (Finset.card_le_card sub)

end OptimalInner.Attach

namespace OptimalInner.Attach
open Core Site
variable {m ν f d : ℕ} {a : Idx m} {i j : Fin ν} {π : ℕ → Site m ν}

theorem not_front (h : Size m ν f d) (w : Leg a i j f d π)
    {k : ℕ} (hk : k < length m ν f d) (early : k+2*scale m ν < D m ν d) :
    ¬ Exclusive a i j f d π k := by
  obtain ⟨v,diff,eq⟩ := sibling h j
  obtain ⟨σ,es,et,run⟩ := realization h a i v
  have one := (claim_A_9 h w.1 w.2.1 w.2.2 le_rfl).2.1
  have two := (claim_A_9 h run es et le_rfl).2.1
  have same (z : ℕ) (hz : z ≤ k+1) : π z = σ z := by
    rw [one _ (by omega),two _ (by omega)]
    unfold route
    rw [Tree.merge (scale_pos h) eq (by omega : 2*scale m ν ≤ D m ν d-z)]
  intro ex
  exact diff (ex a i v σ ⟨run,es,et⟩ k hk (by rw [same k (by omega),same (k+1) le_rfl])).2.2.symm

theorem not_back (h : Size m ν f d) (w : Leg a i j f d π)
    {k : ℕ} (hk : k < length m ν f d) (late : D m ν d+f+2*scale m ν ≤ k) :
    ¬ Exclusive a i j f d π k := by
  obtain ⟨u,diff,eq⟩ := sibling h i
  obtain ⟨σ,es,et,run⟩ := realization h a u j
  have one := (claim_A_9 h w.1 w.2.1 w.2.2 le_rfl).2.2.2
  have two := (claim_A_9 h run es et le_rfl).2.2.2
  have same (z : ℕ) (hz : k ≤ z) (hz' : z ≤ length m ν f d) : π z = σ z := by
    let t := length m ν f d-z
    have ht : 2*scale m ν ≤ D m ν d-t := by unfold t length; unfold length at hz'; omega
    have ht' : t ≤ D m ν d := by unfold t length; unfold length at hz'; omega
    have e : length m ν f d-t = z := by unfold t; omega
    have h₁ := one t ht'
    have h₂ := two t ht'
    rw [e] at h₁ h₂
    rw [h₁,h₂]
    unfold route
    rw [Tree.merge (scale_pos h) eq ht]
  intro ex
  exact diff (ex a u j σ ⟨run,es,et⟩ k hk
    (by rw [same k le_rfl hk.le,same (k+1) (by omega) hk])).2.1.symm

theorem private_bounds (h : Size m ν f d) (lg : d*m^3 ≤ ν)
    (w : Leg a i j f d π) :
    f ≤ (distinctSteps a i j f d π).card ∧
      (distinctSteps a i j f d π).card ≤ 257*f := by
  classical
  refine ⟨private_lower h w,?_⟩
  have sub : distinctSteps a i j f d π ⊆
      Finset.Ico (D m ν d-2*scale m ν) (D m ν d+f+2*scale m ν) := by
    intro k hk
    obtain ⟨mem,ex⟩ := Finset.mem_filter.mp hk
    have lt := Finset.mem_range.mp mem
    have left : ¬ k+2*scale m ν < D m ν d := fun h' => not_front h w lt h' ex
    have right : ¬ D m ν d+f+2*scale m ν ≤ k := fun h' => not_back h w lt h' ex
    apply Finset.mem_Ico.mpr
    omega
  have count := Finset.card_le_card sub
  rw [Nat.card_Ico] at count
  have mm : m^2 ≤ ν := by
    have p := Nat.pow_le_pow_right h.mpos (by decide : 2 ≤ 3)
    exact p.trans ((Nat.le_mul_of_pos_left _ h.dpos).trans lg)
  have nm : ν*m ≤ f := by
    apply Nat.le_of_mul_le_mul_left _ h.mpos
    rw [← h.size]
    calc
      _ = ν*m^2 := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ mm
  have es : scale m ν = 64*(ν*m) := by unfold scale; ring
  omega

end OptimalInner.Attach
