import ReachabilityPreservers.Density
namespace ReachabilityPreservers.Density
open Finset
variable {V : Type*} [LinearOrder V] [Fintype V] {G H P Q : Graph V} {d : ℕ}

def layer (H : Graph V) (s : V) : ℕ → Finset V
  | 0 => {s}
  | i+1 => Search.step H (layer H s i)

omit [Fintype V] in
theorem layer_start (H : Graph V) (s : V) (d : ℕ) : s ∈ layer H s d := by
  induction d with
  | zero => simp [layer]
  | succ i ih => exact Search.extensive H _ ih

omit [Fintype V] in
theorem layer_sub (sub : H ⊆ G) (s : V) (d : ℕ) : layer H s d ⊆ layer G s d := by
  induction d with
  | zero => rw [layer,layer]
  | succ i ih =>
    rw [layer,layer,Search.step,Search.step]
    exact union_subset_union ih (image_mono _ fun e he =>
      mem_filter.mpr ⟨sub (mem_filter.mp he).1,ih (mem_filter.mp he).2⟩)

omit [Fintype V] in
theorem sound {s v : V} (h : v ∈ layer H s d) : Reach H s v := by
  induction d generalizing v with
  | zero => rw [layer] at h; rw [mem_singleton.mp h]
  | succ i ih =>
    rcases mem_union.mp h with z|z
    · exact ih z
    obtain ⟨⟨u,w⟩,m,rfl⟩ := mem_image.mp z
    exact (ih (mem_filter.mp m).2).tail (mem_filter.mp m).1

omit [Fintype V] in
theorem cross {s t : V} (r : Reach H s t) (out : t ∉ layer H s d) :
    ∃ e ∈ H, e.2 ∉ layer H s d ∧ e.2 ∈ layer H s (d+1) ∧ Reach H e.2 t := by
  induction r with
  | refl => exact (out (layer_start _ _ _)).elim
  | @tail u v _ m ih =>
    by_cases inc : u ∈ layer H s d
    · exact ⟨(u,v),m,out,mem_union_right _
        (mem_image.mpr ⟨(u,v),mem_filter.mpr ⟨m,inc⟩,rfl⟩),.refl⟩
    obtain ⟨e,h,l,b,w⟩ := ih inc
    exact ⟨e,h,l,b,w.tail m⟩

def visits (H : Graph V) (p : V × V) (d : ℕ) :=
  H.filter fun e => e.2 ∈ layer H p.1 d ∧ p.2 ∈ Search.fromNode H e.2

theorem many {p : V × V} (r : Reach H p.1 p.2) (out : p.2 ∉ layer H p.1 d) :
    d ≤ (visits H p d).card := by
  induction d with
  | zero => exact Nat.zero_le _
  | succ d ih =>
    have u : p.2 ∉ layer H p.1 d := fun h => out (Search.extensive H _ h)
    obtain ⟨e,h,l,b,w⟩ := cross r u
    apply Nat.lt_of_le_of_lt (ih u)
    apply card_lt_card
    refine ⟨?_,fun y => l (mem_filter.mp (y (show e ∈ visits H p (d+1) from
      mem_filter.mpr ⟨h,b,(Search.from_spec _ _ _).mpr w⟩))).2.1⟩
    intro f m
    obtain ⟨t,a,n⟩ := mem_filter.mp m
    exact mem_filter.mpr ⟨t,Search.extensive H _ a,n⟩

def fans (H Q : Graph V) (v : V) := Q.filter fun p => v ∈ Search.middle H p

theorem popular (pos : 0 < d) (live : Q.Nonempty)
    (r : ∀ p ∈ Q, Reach H p.1 p.2) (far : ∀ p ∈ Q, p.2 ∉ layer H p.1 d) :
    ∃ v, Q.card*d ≤ H.card*(fans H Q v).card := by
  have total : Q.card*d ≤ ∑ e ∈ H, (fans H Q e.2).card := by
    simp only [fans,card_filter]
    rw [sum_comm]
    calc
      _ = ∑ _p ∈ Q, d := by simp
      _ ≤ _ := by
        apply sum_le_sum
        intro p hp
        apply (many (r p hp) (far p hp)).trans
        rw [← card_filter]
        apply card_le_card
        intro e m
        obtain ⟨h,a,b⟩ := mem_filter.mp m
        apply mem_filter.mpr
        rw [Search.middle_eq]
        exact ⟨h,mem_via.mpr ⟨sound a,(Search.from_spec _ _ _).mp b⟩⟩
  have hn : H.Nonempty := by
    by_contra! h
    simp [h,(card_pos.mpr live).ne',pos.ne'] at total
  obtain ⟨e,_,b⟩ := exists_max_image H (fun e => (fans H Q e.2).card) hn
  refine ⟨e.2,total.trans ?_⟩
  simpa using sum_le_sum (s := H) (fun f hf => b f hf)

def closePairs (H Q : Graph V) (d : ℕ) :=
  Q.filter fun p => p.2 ∈ layer H p.1 d

def cheap (G H Q : Graph V) (d k F : ℕ) (B : Graph V) :=
  Q.card ≤ 2*(closePairs H Q d).card →
    B ⊆ G ∧ Q.card ≤ 4*(served Q B).card ∧ B.card ≤ F*k*H.card

def dense (G H Q : Graph V) (d k F : ℕ) (J : V → Graph V) :=
  ∀ v, 0 < (fans H Q v).card → valid G Q (J v) ∧
    (J v).card*(fans H Q v).card ≤ 2*F*d*k*(served Q (J v)).card

omit [Fintype V] in
theorem layer_mono (H : Graph V) (s : V) (d : ℕ) :
    layer H s d ⊆ layer H s (d+1) := Search.extensive H _

def options (B : Graph V) (J : V → Graph V) :=
  B :: ((univ : Finset V).sort.map J)

theorem option_count (B : Graph V) (J : V → Graph V) :
    (options B J).length = Fintype.card V + 1 := by simp [options]

theorem fourth {k F : ℕ} (pos : 0 < d) (live : Q.Nonempty)
    (r : ∀ p ∈ Q, Reach H p.1 p.2)
    {B : Graph V} {J : V → Graph V}
    (short : cheap G H Q d k F B) (long : dense G H Q d k F J) :
    ∃ A ∈ options B J, good G Q (4*F*k*H.card) A := by
  have q := card_pos.mpr live
  by_cases h : Q.card ≤ 2*(closePairs H Q d).card
  · obtain ⟨sub,gain,b⟩ := short h
    refine ⟨B,by simp [options],⟨sub,by omega⟩,(Nat.mul_le_mul b gain).trans ?_⟩
    exact le_of_eq (by ring)
  let R := Q \ closePairs H Q d
  have u : R.card = Q.card-(closePairs H Q d).card := card_sdiff_of_subset (filter_subset _ _)
  have inc : R ⊆ Q := sdiff_subset
  have l : 0 < R.card := by omega
  obtain ⟨v,t⟩ := popular pos (card_pos.mp l) (fun p hp => r p (inc hp))
    (fun p hp m => (mem_sdiff.mp hp).2 (mem_filter.mpr ⟨inc hp,m⟩))
  have b : Q.card*d ≤ 2*H.card*(fans H Q v).card := by
    calc
      _ ≤ 2*R.card*d := Nat.mul_le_mul_right _ (by omega)
      _ ≤ 2*(H.card*(fans H R v).card) := by rw [mul_assoc]; exact Nat.mul_le_mul_left _ t
      _ ≤ 2*(H.card*(fans H Q v).card) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
        (card_le_card (filter_subset_filter _ inc)))
      _ = _ := by ring
  have z : 0 < (fans H Q v).card := Nat.pos_of_mul_pos_left ((Nat.mul_pos q pos).trans_le b)
  obtain ⟨a,c⟩ := long v z
  refine ⟨J v,List.mem_cons_of_mem _ (List.mem_map.mpr ⟨v,by simp,rfl⟩),a,
    Nat.le_of_mul_le_mul_right ?_ pos⟩
  calc
    _ = (J v).card*(Q.card*d) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ b
    _ = 2*H.card*((J v).card*(fans H Q v).card) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ c
    _ = _ := by ring
end ReachabilityPreservers.Density
