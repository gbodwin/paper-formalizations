import VFTEmulators.ArmPath
namespace VFTEmulators.Dual
open Finset
open scoped ENNReal
noncomputable section
variable {k j τ d f : ℕ}
variable {V B : Type*} [DecidableEq V] [Fintype V] {G : Graph V} {J : Graph B}
    {W : Sym2 V → ℝ≥0∞} {π : B → V} {ρ : Sym2 B → ℕ}
    {F : Sym2 B → Finset V} {pref : Sym2 B → Ledger V}
    {e : Sym2 B} {h : List (Sym2 V)}


def Low (h : List (Sym2 V)) (J : Graph B) (π : B → V) (G : Graph V)
    (ρ : Sym2 B → ℕ) (F : Sym2 B → Finset V) (pref : Sym2 B → Ledger V)
    (f k d : ℕ) :=
  ∀ e ∈ J, Recorded G unitW f (2*k-1) (bound G k d)
      (localCharges (16*k*d) k) (pref e) ∧
    (pref e).1 <+: h ∧
    (∑ p ∈ feasible (pref e).1.toFinset (F e) (leftEnd π e) (rightEnd π e) k,
      (pref e).2 p) < f*d^(k-1) ∧
    ∀ b ∈ J, (projectEdge π b ∈ (pref e).1 ↔ ρ b < ρ e)

def saturated (π : B → V)
    (F : Sym2 B → Finset V) (pref : Sym2 B → Ledger V)
    (k d τ : ℕ) (e : Sym2 B) (j : ℕ) :=
  (feasible (pref e).1.toFinset (F e)
    (leftEnd π e) (rightEnd π e) k).filter fun uv =>
      2 ≤ j ∧ τ^(j/2)*d^(k-j) ≤ 2*(pref e).2 uv

theorem saturated_mass (low : Low h J π G ρ F pref f k d)
    (he : e ∈ J) :
    (saturated π F pref k d τ e j).card * (τ^(j/2)*d^(k-j)) ≤ 2*(f*d^(k-1)) := by
  let A := saturated π F pref k d τ e j
  have per : ∀ uv ∈ A, τ^(j/2)*d^(k-j) ≤ 2*(pref e).2 uv :=
    fun _ hu => (mem_filter.mp hu).2.2
  have bound := sum_le_sum per
  rw [sum_const,Nat.nsmul_eq_mul,← mul_sum] at bound
  have sub : A ⊆ feasible (pref e).1.toFinset (F e)
      (leftEnd π e) (rightEnd π e) k := filter_subset ..
  exact bound.trans (Nat.mul_le_mul_left _ ((sum_le_sum_of_subset sub).trans (low e he).2.2.1.le))

variable [DecidableEq B] [Fintype B]
local notation "rule" => gate J π ρ pref k d τ

def excluded (J : Graph B) (π : B → V) (ρ : Sym2 B → ℕ) (F : Sym2 B → Finset V)
    (pref : Sym2 B → Ledger V)
    (k d τ : ℕ) (e : Sym2 B) (i : Fin k) :=
  (saturated π F pref k d τ e (i.val+1)).biUnion fun uv =>
    (births J π ρ F k (gate J π ρ pref k d τ) (i.val+1) uv e).image (support π)

theorem exclusions_few (low : Low h J π G ρ F pref f k d)
    (hw : Set.InjOn ρ ↑J) (unique : Set.InjOn (projectEdge π) ↑J)
    (money : Funded J π ρ pref k d) (hd : 0 < d) (ht : 0 < τ)
    (large : 16*k*k*f ≤ τ) (base : 4*k ≤ τ) (he : e ∈ J) (i : Fin k) :
    4*k*(excluded J π ρ F pref k d τ e i).card ≤ d^i.val := by
  let j := i.val+1
  let A := saturated π F pref k d τ e j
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
  have cnt : (excluded J π ρ F pref k d τ e i).card ≤ A.card*(2*j*τ^(j/2-1)) := by
    have total := sum_le_sum per
    rw [sum_const,Nat.nsmul_eq_mul] at total
    exact card_biUnion_le.trans total
  exact exclusion_arithmetic hj i.isLt hd ht large (saturated_mass low he) cnt

theorem exclusions_nodes (record : GreedyRecord J π ρ F f k G (ones V) (fun e => (pref e).1.toFinset))
    (hw : Set.InjOn ρ ↑J) (i : Fin k) :
    ∀ S ∈ excluded J π ρ F pref k d τ e i, S.card = 2+i.val := by
  intro S mem
  obtain ⟨uv,_,m⟩ := mem_biUnion.mp mem
  obtain ⟨p,mp,rfl⟩ := mem_image.mp m
  obtain ⟨len,h,_⟩ := births_mem.mp mp
  have ne : p ≠ [] := by intro eq; simp [eq] at len
  rw [h.simple ne record hw,len]
  omega

theorem exclusions_cover (record : GreedyRecord J π ρ F f k G (ones V) (fun e => (pref e).1.toFinset))
    (hw : Set.InjOn ρ ↑J) :
    Covers J π ρ F (excluded J π ρ F pref k d τ) rule := by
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
  have use := candidate_feasible record hw can top ends
  have sat : uv ∈ saturated π F pref k d τ e (i.val+1) :=
    mem_filter.mpr ⟨use,big,high⟩
  exact mem_biUnion.mpr ⟨uv,sat,mem_image.mpr ⟨_,births_mem.mpr
    ⟨len,can,⟨l,r,rfl,top,dl,dr⟩,ends⟩,rfl⟩⟩

theorem actual_funding {h : List (Sym2 V)} (hd : 0 < d) (hk : 0 < k)
    {F : Sym2 (BucketV (16*k*d) h) → Finset V}
    {pref : Sym2 (BucketV (16*k*d) h) → Ledger V}
    {ρ : Sym2 (BucketV (16*k*d) h) → ℕ}
    (low : Low h (partitioned (16*k*d) h) (owner (16*k*d) h) G ρ F pref f k d) :
    Funded (partitioned (16*k*d) h) (owner (16*k*d) h) ρ pref k d := by
  intro e he j hj jk uv A ends len before
  obtain ⟨rec0,pre,_,rank⟩ := low e he
  have inside : ∀ p ∈ A, ∀ a ∈ p, a ∈ partitioned (16*k*d) h := by
    intro p hp
    obtain ⟨x,y,t,_⟩ := ends p hp
    exact t.inside
  have base : d ≤ 16*k*d := Nat.le_mul_of_pos_left _ (by positivity)
  exact (Nat.mul_le_mul_left A.card (Nat.pow_le_pow_left base (k-j))).trans
    (slot_capacity (hd.trans_le base) pre rec0 A ends (fun p hp a ha =>
      (rank a (inside p hp a ha)).mpr (before p hp a ha)) len hj jk)

theorem actual_selection [Nonempty V] {h : List (Sym2 V)} (hd : 0 < d) (hk : 0 < k)
    (ht : 0 < τ) (large : 16*k*k*f ≤ τ) (base : 4*k ≤ τ)
    {F : Sym2 (BucketV (16*k*d) h) → Finset V}
    {pref : Sym2 (BucketV (16*k*d) h) → Ledger V}
    {ρ : Sym2 (BucketV (16*k*d) h) → ℕ}
    (low : Low h (partitioned (16*k*d) h) (owner (16*k*d) h) G ρ F pref f k d)
    (record : GreedyRecord (partitioned (16*k*d) h) (owner (16*k*d) h) ρ F f k G (ones V)
      (fun e => (pref e).1.toFinset))
    (hw : Set.InjOn ρ ↑(partitioned (16*k*d) h)) :
    Selection (partitioned (16*k*d) h) (owner (16*k*d) h) ρ F k d τ := by
  have unique := partitioned_unique (16*k*d) h
  have money := actual_funding hd hk low
  exact ⟨_,_,exclusions_cover record hw,gate_quota hw unique money hd base ht,
    fun _ he => exclusions_few low hw unique money hd ht large base he,
    fun _ _ i => exclusions_nodes record hw i⟩

end
end VFTEmulators.Dual
