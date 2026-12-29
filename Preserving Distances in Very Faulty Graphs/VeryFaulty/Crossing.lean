import VeryFaulty.Walk

/-! A common weighted construction for §§4.3 and 4.4.
The two spines are [0,k) and [k,2k), with all remaining vertices isolated.
In the one-fault family the right spine is omitted. -/
namespace VeryFaulty.Crossing
open Finset
variable {n k : ℕ}
abbrev Bits (k : ℕ) := Fin k × Fin k → Bool
def L (h : 2*k ≤ n) (i : Fin k) : Fin n := ⟨i,by omega⟩
def R (h : 2*k ≤ n) (i : Fin k) : Fin n := ⟨k+i.val,by omega⟩
def zero (hk : 0 < k) : Fin k := ⟨0,hk⟩
def Spine (a k : ℕ) (x y : Fin n) : Prop :=
  a ≤ x.val ∧ y.val = x.val + 1 ∧ y.val < a+k

noncomputable def graph (h : 2*k ≤ n) (two : Bool) (B : Bits k) : Edges (Fin n) := by
  classical
  exact univ.filter fun (x,y) => Spine 0 k x y ∨ (two = true ∧ Spine k k x y) ∨
    ∃ i j, x = L h i ∧ y = R h j ∧ B (i,j) = true

theorem mem {h : 2*k ≤ n} {two : Bool} {B : Bits k} {x y : Fin n} :
    (x,y) ∈ graph h two B ↔ Spine 0 k x y ∨ (two = true ∧ Spine k k x y) ∨
    ∃ i j, x = L h i ∧ y = R h j ∧ B (i,j) = true := by simp [graph]

theorem simple {h : 2*k ≤ n} {two : Bool} {B : Bits k} {x y : Fin n}
    (he : (x,y) ∈ graph h two B) : x < y := by
  rcases mem.mp he with h₁ | ⟨_,h₂⟩ | ⟨i,j,rfl,rfl,_⟩
  · unfold Spine at h₁; omega
  · unfold Spine at h₂; omega
  · simp only [Fin.lt_def,L,R]; omega

def cost (k : ℕ) : Cost (Fin n) := fun (x,y) =>
  if x.val < k ∧ k ≤ y.val then 6*k - x.val - (y.val-k) else 0

def cut (n k a i : ℕ) : Edges (Fin n) :=
  univ.filter fun (x,y) => x.val = a+i ∧ y.val = a+i+1 ∧ y.val < a+k

theorem cut_card (n k a i : ℕ) : (cut n k a i).card ≤ 1 := by
  apply card_le_one.mpr
  rintro ⟨x,y⟩ h₁ ⟨u,v⟩ h₂
  simp [cut] at h₁ h₂
  exact Prod.ext (Fin.ext (h₁.1.trans h₂.1.symm)) (Fin.ext (h₁.2.1.trans h₂.2.1.symm))

def faults (n : ℕ) (two : Bool) (i j : Fin k) : Edges (Fin n) :=
  cut n k 0 i.val ∪ if two then cut n k k j.val else ∅

theorem fault_card (n : ℕ) (two : Bool) (i j : Fin k) :
    (faults n two i j).card ≤ if two then 2 else 1 := by
  cases two
  · simpa [faults] using cut_card n k 0 i.val
  · exact (card_union_le _ _).trans (Nat.add_le_add (cut_card n k 0 i.val) (cut_card n k k j.val))

theorem fault_sub (h : 2*k ≤ n) (two : Bool) (B : Bits k) (i j : Fin k) :
    faults n two i j ⊆ graph h two B := by
  rintro ⟨x,y⟩ he
  apply mem.mpr
  cases two <;> simp [faults,cut,Spine] at he ⊢ <;> grind

def target (h : 2*k ≤ n) (hk : 0 < k) (two : Bool) (j : Fin k) :=
  R h (if two then zero hk else j)

theorem climb (E : Edges (Fin n)) (w : Cost (Fin n)) (a : Fin k → Fin n) (hk : 0 < k)
    (i : Fin k) (step : ∀ u v : Fin k, v.val = u.val + 1 → v ≤ i →
      (a u,a v) ∈ E ∧ w (a u,a v) = 0) : Walk E w (a (zero hk)) (a i) 0 := by
  suffices ∀ j : Fin k, j ≤ i → Walk E w (a (zero hk)) (a j) 0 from this i le_rfl
  rintro ⟨j,hj⟩ hji
  induction j with
  | zero => exact .nil
  | succ j ih =>
    have hs := step ⟨j,by omega⟩ ⟨j+1,hj⟩ rfl hji
    simpa only [hs.2] using (ih (by omega) (by simp only [Fin.le_def] at *; omega)).forward hs.1

def price (i j : Fin k) := 6*k-i.val-j.val

theorem attain (h : 2*k ≤ n) (hk : 0 < k) (two : Bool) (B : Bits k)
    (i j : Fin k) (bij : B (i,j) = true) :
    Walk (graph h two B \ faults n two i j) (cost k) (L h (zero hk))
      (target h hk two j) (price i j) := by
  have pl : Walk (graph h two B \ faults n two i j) (cost k)
      (L h (zero hk)) (L h i) 0 := by
    apply climb _ _ _ hk
    intro u v huv hvi
    refine ⟨mem_sdiff.mpr ⟨mem.mpr (.inl ?_),?_⟩,?_⟩
    · simp [Spine,L,huv]; omega
    · cases two <;> simp [faults,cut,L] <;> omega
    · simp [cost,L]
  have pr : Walk (graph h two B \ faults n two i j) (cost k)
      (target h hk two j) (R h j) 0 := by
    cases two
    · exact .nil
    · apply climb _ _ (R h) hk
      intro u v huv hvj
      refine ⟨mem_sdiff.mpr ⟨mem.mpr (.inr (.inl ⟨rfl,?_⟩)),?_⟩,?_⟩
      · simp [Spine,R]; omega
      · simp [faults,cut,R]; omega
      · simp [cost,R]
  have he : (L h i,R h j) ∈ graph h two B \ faults n two i j := by
    refine mem_sdiff.mpr ⟨mem.mpr (.inr (.inr ⟨i,j,rfl,rfl,bij⟩)),?_⟩
    cases two <;> simp [faults,cut,L,R]
  simpa [cost,L,R,price] using (pl.forward he).append pr.reverse

def phi (two : Bool) (i j : Fin k) (x : Fin n) : ℕ :=
  if x.val ≤ i.val then 0
  else if k ≤ x.val ∧ (if two then x.val ≤ k+j.val else x.val = k+j.val) then price i j + 1
  else 3*k

theorem separates (h : 2*k ≤ n) (hk : 0 < k) (two : Bool) (B : Bits k)
    (i j : Fin k) (H : Edges (Fin n)) (sub : H ⊆ graph h two B)
    (p : Within (H \ faults n two i j) (cost k) (L h (zero hk))
      (target h hk two j) (price i j)) : (L h i,R h j) ∈ H := by
  by_contra hn
  have hf : Feasible (H \ faults n two i j) (cost k) (phi two i j) := by
    intro x y he
    obtain ⟨hh,he⟩ := mem_sdiff.mp he
    rcases mem.mp (sub hh) with h₁ | ⟨rfl,h₂⟩ | ⟨u,v,rfl,rfl,_⟩
    · unfold Spine at h₁
      have hcut : (x,y) ∉ cut n k 0 i.val := fun hx => he (mem_union_left _ hx)
      simp [cut] at hcut
      simp only [phi,cost]
      split_ifs <;> omega
    · unfold Spine at h₂
      simp [faults,cut] at he
      simp only [phi,cost,ite_true]
      split_ifs <;> omega
    · have hne : u ≠ i ∨ v ≠ j := by by_contra! heq; exact hn (heq.1 ▸ heq.2 ▸ hh)
      cases two <;> simp [phi,cost,L,R,price] <;> split_ifs <;> omega
  obtain ⟨d,p,hd⟩ := p
  have hl := potential hf p
  cases two <;> simp [target,phi,L,R,zero] at hl <;> split at hl <;> omega

end VeryFaulty.Crossing
