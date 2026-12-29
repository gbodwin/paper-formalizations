import VeryFaulty.Crossing
import Mathlib.Data.Fintype.BigOperators

namespace VeryFaulty
open Crossing Finset
variable {n k : ℕ}

def Simple (E : Edges (Fin n)) : Prop := ∀ ⦃x y⦄, (x,y) ∈ E → x < y

theorem force (h : 2*k ≤ n) (hk : 0 < k) (two : Bool) (P H : Edges (Fin n))
    (hp : FT (graph h two (fun _ => true)) H (cost k) P (if two then 2 else 1) 0)
    (i j : Fin k) (hd : (L h (zero hk),target h hk two j) ∈ P) : (L h i,R h j) ∈ H := by
  apply separates h hk two _ i j H hp.1
  exact hp.2 (fault_sub h two _ i j) (fault_card n two i j) hd
    ⟨_,attain h hk two _ i j rfl,le_rfl⟩

theorem count_cross (h : 2*k ≤ n) (H : Edges (Fin n)) (J : Finset (Fin k))
    (hf : ∀ i j, j ∈ J → (L h i,R h j) ∈ H) : k*J.card ≤ H.card := by
  have hc : (univ ×ˢ J : Finset (Fin k × Fin k)).card ≤ H.card := by
    apply card_le_card_of_injOn (fun z => (L h z.1,R h z.2))
    · intro z hz
      exact hf _ _ (mem_product.mp hz).2
    · rintro ⟨a,b⟩ _ ⟨c,d⟩ _ he
      simp [L,R,Fin.ext_iff] at he
      exact Prod.ext (Fin.ext he.1) (Fin.ext he.2)
  simpa using hc

/-- Theorem 4.3. Exactly n vertices and p distinct unordered demands.
One orientation represents each edge and demand. -/
theorem theorem43 (n p : ℕ) (hn : 2 ≤ n) (_hp : 1 ≤ p) (hu : p ≤ n.choose 2) :
    ∃ (E : Edges (Fin n)) (w : Cost (Fin n)) (P : Edges (Fin n)),
    Simple E ∧ Simple P ∧ P.card = p ∧
    ∀ H, FT E H w P 1 0 → min (n*p) (n*n) ≤ 9*H.card := by
  let k := n / 2
  have hk : 0 < k := by unfold k; omega
  have h : 2*k ≤ n := by unfold k; omega
  obtain ⟨J,_,_,hj⟩ := exists_subsuperset_card_eq
    (empty_subset (univ : Finset (Fin k))) (n := min p k) (by simp) (by simp)
  let f := fun j : Fin k => (L h (zero hk),R h j)
  let pool := (univ : Edges (Fin n)).filter fun z => z.1 < z.2
  have hsub : J.image f ⊆ pool := by
    intro z hz
    obtain ⟨j,_,rfl⟩ := mem_image.mp hz
    exact mem_filter.mpr ⟨mem_univ _,show L h (zero hk) < R h j by simp only [Fin.lt_def,L,zero,R]; omega⟩
  have hinj : Function.Injective f := by
    intro i j hij
    simpa [f,R,Fin.ext_iff] using hij
  obtain ⟨P,hP,hpool,hcard⟩ := exists_subsuperset_card_eq hsub
    (n := p) (by rw [card_image_of_injective _ hinj,hj]; omega)
    (by simpa [pool,Fintype.card_product_filter_lt] using hu)
  refine ⟨graph h false (fun _ => true),cost k,P,fun _ _ he => simple he,
    fun _ _ he => (mem_filter.mp (hpool he)).2,hcard,?_⟩
  intro H hft
  have hc := count_cross h H J fun i j hj' =>
    force h hk false P H hft i j (hP (mem_image_of_mem f hj'))
  have h₁ : n ≤ 3*k := by unfold k; omega
  have h₂ : min p n ≤ 3*J.card := by omega
  rw [Nat.mul_min_mul_left]
  calc
    _ ≤ 3*k*(3*J.card) := Nat.mul_le_mul h₁ h₂
    _ = 9*(k*J.card) := by ring
    _ ≤ _ := Nat.mul_le_mul_left 9 hc

/-- Theorem 4.4, preserver part. -/
theorem theorem44_edges (n : ℕ) (hn : 2 ≤ n) :
    ∃ (E : Edges (Fin n)) (w : Cost (Fin n)) (s t : Fin n),
    Simple E ∧ s ≠ t ∧ ∀ H, FT E H w {(s,t)} 2 0 → (n/2)^2 ≤ H.card := by
  let k := n/2
  have hk : 0 < k := by unfold k; omega
  have h : 2*k ≤ n := by unfold k; omega
  refine ⟨graph h true (fun _ => true),cost k,L h (zero hk),R h (zero hk),
    fun _ _ he => simple he,by simp [L,R,zero,Fin.ext_iff]; omega,?_⟩
  intro H hft
  have hc := count_cross h H univ fun i j _ =>
    force h hk true _ H hft i j (mem_singleton_self _)
  simpa [pow_two,k] using hc

/-- A representation and a common decoder. Only legal queries have to be answered.
An answer is the set of thresholds at least the true distance, empty for infinity. -/
def ExactDSO {State : Type} (enc : Edges (Fin n) → State)
    (dec : State → Edges (Fin n) → Set ℕ) (E : Edges (Fin n))
    (w : Cost (Fin n)) (s t : Fin n) (f : ℕ) : Prop :=
  ∀ ⦃F : Edges (Fin n)⦄, F ⊆ E → F.card ≤ f → dec (enc E) F = distance (E \ F) w s t

theorem recover (h : 2*k ≤ n) (hk : 0 < k) (B : Bits k) (i j : Fin k) :
    price i j ∈ distance (graph h true B \ faults n true i j) (cost k)
      (L h (zero hk)) (R h (zero hk)) ↔ B (i,j) = true := by
  constructor
  · intro hw
    have he := separates h hk true B i j _ (Subset.refl _) hw
    rcases Crossing.mem.mp he with hl | ⟨_,hr⟩ | ⟨u,v,hu,hv,hb⟩
    · simp [Spine,L,R] at hl
    · simp [Spine,L,R] at hr; omega
    · have hi : i = u := by simpa [L,Fin.ext_iff] using hu
      have hj : j = v := by simpa [R,Fin.ext_iff] using hv
      rw [hi,hj,hb]
  · intro hb
    exact ⟨_,attain h hk true B i j hb,le_rfl⟩

theorem state_count {State : Type} [Fintype State] (h : 2*k ≤ n) (hk : 0 < k)
    (enc : Edges (Fin n) → State) (dec : State → Edges (Fin n) → Set ℕ)
    (ok : ∀ B, ExactDSO enc dec (graph h true B) (cost k)
      (L h (zero hk)) (R h (zero hk)) 2) : 2^(k^2) ≤ Fintype.card State := by
  have hi : Function.Injective (fun B => enc (graph h true B)) := by
    intro B C he
    change enc (graph h true B) = enc (graph h true C) at he
    funext ⟨i,j⟩
    have hc (D : Bits k) := ok D (fault_sub h true D i j) (fault_card n true i j)
    have hiff : B (i,j) = true ↔ C (i,j) = true := by
      rw [← recover h hk B i j,← recover h hk C i j,← hc B,← hc C,he]
    exact Bool.eq_iff_iff.mpr hiff
  simpa [Bits,Fintype.card_fun,pow_two] using Fintype.card_le_of_injective _ hi

/-- Theorem 4.4, oracle part. All binary words of length at most b
may be used, i.e. up to 2^(b+1)-1 different states. -/
theorem theorem44_bits (n b : ℕ) (_hn : 2 ≤ n) {State : Type} [Fintype State]
    (size : Fintype.card State < 2^(b+1))
    (enc : Edges (Fin n) → State) (dec : State → Edges (Fin n) → Set ℕ)
    (h : 2*(n/2) ≤ n := by omega) (hk : 0 < n/2 := by omega)
    (ok : ∀ B, ExactDSO enc dec (graph h true B) (cost (n/2))
      (L h (zero hk)) (R h (zero hk)) 2) : (n/2)^2 ≤ b := by
  by_contra! hlt
  have hh := state_count h hk enc dec ok
  exact (Nat.not_le_of_lt size) ((Nat.pow_le_pow_right (by decide : 0 < 2) hlt).trans hh)

end VeryFaulty
