import VFTEmulators.Quota

namespace VFTEmulators
open Finset
open scoped ENNReal
noncomputable section
variable {k j τ d f : ℕ}

theorem exclusion_arithmetic {m z : ℕ} (hj : 2 ≤ j) (jk : j ≤ k)
    (hd : 0 < d) (ht : 0 < τ) (large : 16*k*k*f ≤ τ)
    (hits : m*(τ^(j/2)*d^(k-j)) ≤ 2*(f*d^(k-1)))
    (cnt : z ≤ m*(2*j*τ^(j/2-1))) :
    4*k*z ≤ d^(j-1) := by
  let D := τ^(j/2)*d^(k-j)
  let R := τ^(j/2-1)
  have pos : 0 < D := Nat.mul_pos (pow_pos ht _) (pow_pos hd _)
  have pow : d^(k-1) = d^(j-1)*d^(k-j) := by
    rw [← pow_add,show j-1+(k-j) = k-1 by omega]
  have eq : τ*R = τ^(j/2) := by
    rw [show R = τ^(j/2-1) from rfl,← pow_succ',show j/2-1+1 = j/2 by omega]
  apply Nat.le_of_mul_le_mul_right _ pos
  calc
    _ ≤ 4*k*(m*(2*j*R))*D := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ cnt)
    _ = 8*k*j*R*(m*D) := by ring
    _ ≤ 8*k*j*R*(2*(f*d^(k-1))) := Nat.mul_le_mul_left _ hits
    _ = 16*k*j*f*R*d^(k-1) := by ring
    _ ≤ τ*R*d^(k-1) := by
      have a : 16*k*j*f ≤ 16*k*k*f := by gcongr
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (a.trans large))
    _ = d^(j-1)*D := by rw [pow,eq]; unfold D; ring

variable {V B : Type*} [DecidableEq V] [Fintype V] {G : Graph V} {J : Graph B}
    {W : Sym2 V → ℝ≥0∞} {π : B → V} {ρ : Sym2 B → ℕ}
    {F : Sym2 B → Finset V} {pref : Sym2 B → Ledger V}
    {e : Sym2 B} {h : List (Sym2 V)}

def saturated (G : Graph V) (W : Sym2 V → ℝ≥0∞) (π : B → V)
    (F : Sym2 B → Finset V) (pref : Sym2 B → Ledger V)
    (k d τ : ℕ) (e : Sym2 B) (j : ℕ) :=
  (useful G (pref e).1.toFinset (undirected W) (2*k-1) (F e)
    (leftEnd π e) (rightEnd π e)).filter fun uv =>
      2 ≤ j ∧ τ^(j/2)*d^(k-j) ≤ 2*(pref e).2 uv

theorem saturated_mass (low : LowPrefixes h J π G W ρ F pref f k d)
    (he : e ∈ J) :
    (saturated G W π F pref k d τ e j).card * (τ^(j/2)*d^(k-j)) ≤ 2*(f*d^(k-1)) := by
  let A := saturated G W π F pref k d τ e j
  have per : ∀ uv ∈ A, τ^(j/2)*d^(k-j) ≤ 2*(pref e).2 uv :=
    fun _ hu => (mem_filter.mp hu).2.2
  have bound := sum_le_sum per
  rw [sum_const,Nat.nsmul_eq_mul,← mul_sum] at bound
  have sub : A ⊆ useful G (pref e).1.toFinset (undirected W) (2*k-1) (F e)
      (leftEnd π e) (rightEnd π e) := filter_subset ..
  exact bound.trans (Nat.mul_le_mul_left _ ((sum_le_sum_of_subset sub).trans (low e he).2.2.1.le))

variable [DecidableEq B] [Fintype B]
local notation "rule" => gate J π ρ pref k d τ

def excluded (J : Graph B) (π : B → V) (ρ : Sym2 B → ℕ) (F : Sym2 B → Finset V)
    (G : Graph V) (W : Sym2 V → ℝ≥0∞) (pref : Sym2 B → Ledger V)
    (k d τ : ℕ) (e : Sym2 B) (i : Fin k) :=
  (saturated G W π F pref k d τ e (i.val+1)).biUnion fun uv =>
    (births J π ρ F k (gate J π ρ pref k d τ) (i.val+1) uv e).image (support π)

theorem exclusions_few (low : LowPrefixes h J π G W ρ F pref f k d)
    (hw : Set.InjOn ρ ↑J) (unique : Set.InjOn (projectEdge π) ↑J)
    (money : Funded J π ρ pref k d) (hd : 0 < d) (ht : 0 < τ)
    (large : 16*k*k*f ≤ τ) (base : 4*k ≤ τ) (he : e ∈ J) (i : Fin k) :
    4*k*(excluded J π ρ F G W pref k d τ e i).card ≤ d^i.val := by
  let j := i.val+1
  let A := saturated G W π F pref k d τ e j
  by_cases ex : A.Nonempty
  case neg =>
    have eq : A = ∅ := not_nonempty_iff_eq_empty.mp ex
    unfold A j at eq
    simp [excluded,eq]
  obtain ⟨uv,huv⟩ := ex
  have hj : 2 ≤ j := (mem_filter.mp huv).2.1
  have per : ∀ v ∈ A,
      ((births J π ρ F k rule j v e).image (support π)).card ≤ 2*j*τ^(j/2-1) :=
    fun _ _ => card_image_le.trans (births_bound hj (fun t _ => per_pair hw unique money hd base t))
  have cnt : (excluded J π ρ F G W pref k d τ e i).card ≤ A.card*(2*j*τ^(j/2-1)) := by
    have total := sum_le_sum per
    rw [sum_const,Nat.nsmul_eq_mul] at total
    exact card_biUnion_le.trans total
  exact exclusion_arithmetic hj i.isLt hd ht large (saturated_mass low he) cnt

theorem exclusions_nodes (record : GreedyRecord J π ρ F f k G W (fun e => (pref e).1.toFinset))
    (hw : Set.InjOn ρ ↑J) (i : Fin k) :
    ∀ S ∈ excluded J π ρ F G W pref k d τ e i, S.card = 2+i.val := by
  intro S mem
  obtain ⟨uv,_,m⟩ := mem_biUnion.mp mem
  obtain ⟨p,mp,rfl⟩ := mem_image.mp m
  obtain ⟨len,h,_⟩ := births_mem.mp mp
  have ne : p ≠ [] := by intro eq; simp [eq] at len
  rw [h.simple ne record hw,len]
  omega

theorem exclusions_cover (record : GreedyRecord J π ρ F f k G W (fun e => (pref e).1.toFinset))
    (hw : Set.InjOn ρ ↑J) :
    Covers J π ρ F (excluded J π ρ F G W pref k d τ) rule := by
  intro p hp l e r piece top dl dr bad i eq
  unfold gate at bad
  push Not at bad
  obtain ⟨big,a,ma,maxA,uv,ends,high⟩ := bad
  have can : Candidate J π ρ F k (l ++ e :: r) := ⟨p,hp,piece⟩
  have inc := can.info.2.2.2.2.1
  have me : e ∈ l ++ e :: r := by simp
  have same := hw (inc a ma) (inc e me) (le_antisymm (top a ma) (maxA e me))
  subst a
  have len : (l ++ e :: r).length = i.val+1 := by simp [eq,add_assoc]
  rw [len] at high big
  have use := candidate_useful record hw can top ends
  have sat : uv ∈ saturated G W π F pref k d τ e (i.val+1) :=
    mem_filter.mpr ⟨use,big,high⟩
  exact mem_biUnion.mpr ⟨uv,sat,mem_image.mpr ⟨_,births_mem.mpr
    ⟨len,can,⟨l,r,rfl,top,dl,dr⟩,ends⟩,rfl⟩⟩

end
end VFTEmulators
