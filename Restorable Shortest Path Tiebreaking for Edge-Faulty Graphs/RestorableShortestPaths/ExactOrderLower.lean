import RestorableShortestPaths.PreserverLower

/-! Exact order and prescribed source count in the sourcewise lower bounds. -/
namespace RestorableShortestPaths.PreserverLower
open AppendixTree
variable {n σ f k χ B t m : ℕ}

def Obstruction (n σ f m : ℕ) : Prop :=
  ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G : Graph V) (S : Finset V),
    Fintype.card V = n ∧ S.card = σ ∧
    ∀ H, Preserver G H S Finset.univ f → m ≤ (edges H).card

theorem fit {ds : List ℕ} (p : Leaf ds) (hf : ds.length ≤ f)
    (hk : k ≤ σ) (hs : σ ≤ n) (hn : k*(PreserverLower.nodes ds).card+χ=n) :
    Obstruction n σ f (k*ds.prod*χ) := by
  classical
  have he : Fintype.card (Vertex ds)=(PreserverLower.nodes ds).card :=
    (Fintype.card_congr (nameEquiv ds)).trans (Fintype.card_coe _)
  have size : Fintype.card (Net ds k χ) = n := by simpa [he] using hn
  obtain ⟨sc,low⟩ := exact_lower p k χ
  obtain ⟨S,sub,_,hS⟩ := Finset.exists_subsuperset_card_eq
    (Finset.subset_univ (sources p k χ)) (sc.trans_le hk) (by simpa [size] using hs)
  refine ⟨Net ds k χ,inferInstance,inferInstance,network ds k χ,S,size,hS,?_⟩
  intro H pr
  exact low H ⟨pr.1,fun F hv hF s h => pr.2 F hv (hF.trans hf) s (sub h)⟩

theorem width (hb : 1 ≤ B) (hn : 2*B ≤ n) :
    ∃ t : ℕ, 1 ≤ t ∧ 2*B*t^(f+1) ≤ n ∧ n < 2*B*(t+1)^(f+1) := by
  have ex : ∃ z : ℕ, n < 2*B*z^(f+1) := by
    refine ⟨n+1,lt_of_lt_of_le (Nat.lt_succ_self n) ?_⟩
    have hz : n+1 ≤ (n+1)^(f+1) := by
      simpa using Nat.pow_le_pow_right (by omega : 0<n+1) (by omega : 1≤f+1)
    exact hz.trans (Nat.le_mul_of_pos_left _ (by omega))
  have h := Nat.find_spec ex
  cases he : Nat.find ex with
  | zero => rw [he] at h; simp at h
  | succ t =>
    rw [he] at h
    have ht : 1 ≤ t := by
      by_contra! h0
      rw [show t=0 by omega] at h
      simp at h
      omega
    exact ⟨t,ht,le_of_not_gt (Nat.find_min ex (by omega : t < Nat.find ex)),h⟩

/-- If the teeth fit, put every remaining vertex on the far side.
Otherwise use the zero-depth bipartite instance with extra sources. -/
theorem exact_scale (hn : 2 ≤ n) (hσ : 1 ≤ σ) (hs : σ ≤ n) (f : ℕ) :
    let B := 2*f+1
    ∃ t m : ℕ, Obstruction n σ f m ∧ n ≤ 2*(σ*B*t^(f+1)) ∧
      σ*t^f*(σ*B*t^(f+1)) ≤ (6*B + 2^f*2^(f+1))*m := by
  intro B
  have hb : 1 ≤ B := by unfold B; omega
  by_cases small : 2*(σ*B) ≤ n
  · obtain ⟨t,ht,ok,large⟩ := width (f:=f) (Nat.mul_pos hσ hb) small
    let ds := List.replicate f t
    let a := σ*(PreserverLower.nodes ds).card
    let χ := n-a
    have ha : a ≤ σ*B*t^(f+1) := by
      simpa only [a,ds,B,Nat.mul_assoc] using Nat.mul_le_mul_left σ (node_count t f ht)
    rw [Nat.mul_assoc 2] at ok
    have hc : σ*B*t^(f+1) ≤ χ := by unfold χ; omega
    have fit' : Obstruction n σ f (σ*t^f*χ) := by
      simpa only [List.prod_replicate] using fit (seed ht f) (by simp [ds] : ds.length ≤ f)
        le_rfl hs (show a+χ=n by unfold χ; omega)
    refine ⟨t+1,_,fit',by rw [← Nat.mul_assoc 2]; exact large.le,?_⟩
    have cmp (i : ℕ) : (t+1)^i ≤ 2^i*t^i := by
      rw [←mul_pow]
      exact Nat.pow_le_pow_left (by omega) _
    have left := cmp f
    have right := cmp (f+1)
    have l : σ*(t+1)^f ≤ 2^f*(σ*t^f) := by
      rw [mul_left_comm (2^f)]; exact Nat.mul_le_mul_left σ left
    have r : σ*B*(t+1)^(f+1) ≤ 2^(f+1)*χ := by
      calc
        _ ≤ σ*B*(2^(f+1)*t^(f+1)) := Nat.mul_le_mul_left _ right
        _ = 2^(f+1)*(σ*B*t^(f+1)) := by ac_rfl
        _ ≤ _ := Nat.mul_le_mul_left _ hc
    apply (Nat.mul_le_mul l r).trans
    rw [mul_mul_mul_comm]
    exact Nat.mul_le_mul_right _ (Nat.le_add_left ..)
  · let k := min σ (n/2)
    let χ := n-k
    have fit' : Obstruction n σ f (k*χ) := by
      have size : k*(PreserverLower.nodes []).card+χ=n := by simp [nodes,χ,k]; omega
      simpa using fit .stop (by simp : ([] : List ℕ).length ≤ f) (min_le_left ..) hs size
    refine ⟨1,_,fit',by simpa using (by omega : n ≤ 2*(σ*B)),?_⟩
    have hk : σ ≤ 3*k := by unfold k; omega
    have hc : σ ≤ 2*χ := by unfold χ k; omega
    simp only [one_pow,mul_one]
    calc
      _ ≤ (3*k)*((2*χ)*B) := Nat.mul_le_mul hk (Nat.mul_le_mul_right B hc)
      _ = 6*B*(k*χ) := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.le_add_right ..)


def multiplier (f : ℕ) := 4*(2*f+1)*(6*(2*f+1)+2^f*2^(f+1))

theorem lower_every_order (hn : 2 ≤ n) (hσ : 1 ≤ σ) (hs : σ ≤ n) (f : ℕ) :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G : Graph V) (S : Finset V),
      Fintype.card V = n ∧ S.card = σ ∧ ∀ H, Preserver G H S Finset.univ f →
      n^(2*f+1)*σ ≤ (multiplier f * (edges H).card)^(f+1) := by
  obtain ⟨t,m,⟨V,fin,dec,G,S,card,sc,hard⟩,le,hm⟩ := exact_scale hn hσ hs f
  refine ⟨V,fin,dec,G,S,card,sc,?_⟩
  intro H pr
  have hh := Lower.power_lower σ (2*f+1) t f (σ*(2*f+1)*t^(f+1)) n _
    (by omega) rfl le (hm.trans (Nat.mul_le_mul_left _ (hard H pr)))
  unfold multiplier
  rw [Nat.mul_assoc (4*(2*f+1))]
  exact hh

end RestorableShortestPaths.PreserverLower
