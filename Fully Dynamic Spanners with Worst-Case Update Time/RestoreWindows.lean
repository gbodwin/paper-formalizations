import RestoreResidual
namespace DynamicSpanners.Restore
open Regroup Regroup.Link Finset
variable {V : Type*} [LinearOrder V]

def win (U : Slots V) (j : ℕ) := U j ∪ U (j+1)

theorem enough {f : ℕ → V} {X : Finset V} (ok : Exact f X) {K j d : ℕ}
    (dk : d<K) (room : j*K+d < X.card) : d < (blockAt K f X.card j).card := by
  let p := fun i => f (i+j*K)
  have lt (i : ℕ) (h : i ∈ range (d+1)) : i+j*K < X.card := by rw [mem_range] at h;omega
  have sub : (range (d+1)).image p ⊆ blockAt K f X.card j := by
    intro v m
    obtain ⟨i,h,rfl⟩ := mem_image.mp m
    refine mem_image.mpr ⟨_,mem_filter.mpr ⟨mem_range.mpr (lt i h),?_⟩,rfl⟩
    rw [mem_range] at h
    rw [Nat.add_mul_div_right _ _ (by omega : 0<K),Nat.div_eq_of_lt (by omega : i<K),Nat.zero_add]
  have inj : Set.InjOn p ↑(range (d+1)) := by
    intro i a t b h
    exact Nat.add_right_cancel (ok.2.2 _ (lt i a) _ (lt t b) h)
  have count := card_le_card sub
  rw [card_image_of_injOn inj,card_range] at count;exact count

theorem placed {f : ℕ → V} {X : Finset V} (ok : Exact f X) {K d : ℕ}
    (dk : d<K) {v : V} (m : v ∈ X) :
    ∃ j ≤ X.card/K, v ∈ win (load K f X.card) j ∧
      (d < X.card → d < (win (load K f X.card) j).card) := by
  obtain ⟨i,b,rfl⟩ := ok.2.1 _ m
  have a : f i ∈ blockAt K f X.card (i/K) :=
    mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_range.mpr b,rfl⟩,rfl⟩
  have l : i/K ≤ X.card/K := Nat.div_le_div_right b.le
  have g := Nat.div_mul_le_self i K
  cases eq : i/K with
  | zero =>
    rw [eq] at a
    refine ⟨0,Nat.zero_le _,mem_union_left _ a,fun big => ?_⟩
    exact (enough ok dk (j:=0) (by simpa)).trans_le (card_le_card subset_union_left)
  | succ j =>
    rw [eq] at a l g
    rw [Nat.succ_mul] at g
    refine ⟨j,by omega,mem_union_right _ a,fun _ => ?_⟩
    exact (enough ok dk (j:=j) (by omega)).trans_le (card_le_card subset_union_left)

variable [Fintype V]

def stripe (K : ℕ) (w : Bank V) (u : V) : Book V :=
  (range ((nbr w.graph u).card/K+1)).image (fun j => (u,win ((w.view K).cells u) j))
def panels (K : ℕ) (w : Bank V) := univ.biUnion (stripe K w)

theorem incidence {w : Bank V} (ok : w.ok) {K d : ℕ} (dk : d<K) {u v : V}
    (e : Adj w.graph u v) :
    ∃ X, (u,X) ∈ panels K w ∧ v ∈ X ∧ (d < (nbr w.graph u).card → d < X.card) := by
  obtain ⟨j,l,m,p⟩ := placed (ok u) dk (mem_nbr.mpr e)
  exact ⟨_,mem_biUnion.mpr ⟨u,mem_univ _,mem_image.mpr
    ⟨j,mem_range.mpr (Nat.lt_succ_of_le l),rfl⟩⟩,m,p⟩

theorem fitted {w : Bank V} (ok : w.ok) {K : ℕ} (kp : 0<K) :
    Fits K w.graph (panels K w) := by
  constructor
  · intro u v
    constructor
    · intro e
      obtain ⟨X,a,b,_⟩ := incidence ok kp e
      exact ⟨X,a,b⟩
    · rintro ⟨X,a,b⟩
      obtain ⟨x,_,m⟩ := mem_biUnion.mp a
      obtain ⟨j,_,e⟩ := mem_image.mp m
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
      rcases mem_union.mp b with h|h <;>
        obtain ⟨i,g,rfl⟩ := mem_image.mp h <;>
        exact mem_nbr.mp ((ok _).1 _ (mem_range.mp (mem_filter.mp g).1))
  · apply (Nat.mul_le_mul_right K (card_biUnion_le ..)).trans
    rw [Finset.sum_mul]
    apply le_trans (b := ∑ u, (K+(nbr w.graph u).card))
    · apply sum_le_sum
      intro u _
      have h : (stripe K w u).card ≤ (nbr w.graph u).card/K+1 :=
        card_image_le.trans (card_range _).le
      apply (Nat.mul_le_mul_right _ h).trans
      rw [Nat.succ_mul,Nat.add_comm]
      exact Nat.add_le_add_left (Nat.div_mul_le_self ..) _
    rw [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,Nat.cast_id]
    exact Nat.add_le_add_left (sum_deg _) _
end DynamicSpanners.Restore
