import OnlineReachabilityPreservers.ZoneFrostOffset

/-! Tag by the highest score on the compressed grid. Only the original coarse cells and the retained labels incur a charge. -/

set_option autoImplicit false
namespace OnlineReachabilityPreservers.RankMesh
open WindowPair Finset
variable {p q T L G : ℕ} {s u : Finset (Fin p)} {a : Fin q → Fin p → ℕ} {b : Fin p → ℕ}
def Price (q : ℕ) := 20^q * 5

def Pack (s : Finset (Fin p)) (a : Fin q → Fin p → ℕ) (b : Fin p → ℕ) (L m B : ℕ) :=
  ∃ n, n*L ≤ B ∧ ∃ v ⊆ s, m ≤ Price q * v.card ∧ ∃ tag : Fin p → ℕ,
    (∀ i ∈ v, tag i < n) ∧ (∀ j, (v.filter fun i => tag i = j).card ≤ L) ∧
    Separate s v tag b ∧ ∀ j, Separate s v tag (a j)

theorem pack (part : u ⊆ s) (order : ∀ j, Ordered s (a j) b) (top : ∀ i, b i ≤ rank s i)
    (pos : 0 < L) (pg : 0 < G)
    (jump : ∀ j, (∀ i ∈ u, b i/L ≤ a j i/L+1) ∨
      ∃ d : ℕ, ∀ i ∈ u, b i/L/G/2^d ≤ a j i/L/G/2^d + 3 ∧ a j i/L/G/2^d < b i/L/G/2^d) :
    Pack s a b L u.card (s.card/G + 2*u.card + L) := by
  obtain ⟨f,mono,fit,refineGrid,near,load⟩ := mesh part pos pg
  have metrics (j) : ∃ F, Metric s u (a j) b f F := by
    rcases jump j with close|⟨d,far⟩
    · exact ⟨f,mono,fun _ _ => id,fun i hi => near _ _ (close i hi),fun _ _ => id⟩
    exact ⟨fun x => x/L/G/2^d,fun _ _ e => Nat.div_le_div_right
      (Nat.div_le_div_right (Nat.div_le_div_right e)),
      fun x y e => by rw [refineGrid x y e],fun i hi => (far i hi).1,
      fun i hi e => ((far i hi).2.ne' e).elim⟩
  have stages (J : Finset (Fin q)) :
      ∃ v ⊆ u, u.card ≤ 20^J.card * v.card ∧ ∀ j ∈ J, Clear s v (a j) b f := by
    induction J using Finset.induction_on with
    | empty => exact ⟨u,Subset.rfl,by simp,by simp⟩
    | @insert j J off ih =>
      obtain ⟨v,sub,paid,clear⟩ := ih
      obtain ⟨_,m⟩ := metrics j
      obtain ⟨w,wv,cost,ok⟩ := one (order j) mono m sub
      refine ⟨w,wv.trans sub,paid.trans ?_,?_⟩
      · rw [card_insert_of_notMem off,pow_succ,mul_assoc]
        exact Nat.mul_le_mul_left _ cost
      intro z hz
      rcases mem_insert.mp hz with rfl|on
      · exact ok
      exact (clear z on).restrict wv
  obtain ⟨v,sub,credit,clear⟩ := stages univ
  rw [card_univ,Fintype.card_fin] at credit
  let K := s.card/L/G + u.card/L
  let actual (i : Fin p) : Fin (K+1) := ⟨f (rank s i),Nat.lt_succ_of_le (fit _ (rank_le ..))⟩
  let high (i : Fin p) : Fin (K+1) := ⟨f (b i),Nat.lt_succ_of_le (fit _ ((top i).trans (rank_le ..)))⟩
  have capacity (j) : (v.filter fun i => actual i = j).card ≤ L := by
    refine (card_le_card ?_).trans (load j.val)
    exact fun i hi => mem_filter.mpr ⟨sub (mem_filter.mp hi).1,congrArg Fin.val (mem_filter.mp hi).2⟩
  obtain ⟨w,wv,cost,tag,width,agree,force⟩ := halfSix_sparse_tags v pos actual high capacity
  let label (i) := (tag i).val
  have separate {c : Fin p → ℕ} (cl : Clear s v c b f) : Separate s w label c := by
    intro i z R hi hz hr eq l r
    have same : f (b i) = f (b z) := congrArg Fin.val (agree i hi z hz (Fin.ext eq))
    exact congrArg Fin.val (force R hr i hi (Fin.ext (cl i (wv hi) z (wv hz) R (wv hr) same l r)))
  refine ⟨K+v.card/L+1,?_,w,wv.trans (sub.trans part),?_,label,fun i _ => (tag i).isLt,
    ?_,separate ?_,fun j => separate (clear j (mem_univ _))⟩
  · have coarse : s.card/L/G * L ≤ s.card/G := by
      rw [Nat.div_div_eq_div_mul,mul_comm L G,← Nat.div_div_eq_div_mul]
      exact Nat.div_mul_le_self ..
    have := Nat.div_mul_le_self u.card L
    have := (Nat.div_mul_le_self v.card L).trans (card_le_card sub)
    unfold K
    simp only [add_mul,one_mul]
    omega
  · rw [Price,mul_assoc]
    exact credit.trans (Nat.mul_le_mul_left _ cost)
  · intro j
    by_cases h : ∃ i, label i = j
    · obtain ⟨i,rfl⟩ := h
      refine (card_le_card ?_).trans (width (tag i))
      intro z hz
      exact mem_filter.mpr ⟨(mem_filter.mp hz).1,Fin.ext (mem_filter.mp hz).2⟩
    push Not at h
    simp [h]
  intro i _ z _ R _ eq l r
  exact le_antisymm (mono r) (eq.trans_le (mono l))

end OnlineReachabilityPreservers.RankMesh
