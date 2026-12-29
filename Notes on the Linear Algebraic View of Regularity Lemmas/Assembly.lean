import Blocks
namespace Balanced
open Notes Finset
variable {α : Type} [LinearOrder α] [Fintype α]

theorem local_left {d : ℕ} (hd : 0 < d) {P : Parts α} (hp : Partition P)
    {U : Finset α} (hu : U ∈ P) (x : α) :
    x ∈ U ∧ x ∈ leftover (pack d P) ↔ x ∈ tailSet d U := by
  rw [← (block_spec hd U).2.2.2.2 x]
  have ht : x ∈ leftover (pack d P) ↔ ∀ W ∈ pack d P, x ∉ W := by simp [leftover]
  rw [ht]
  constructor
  · rintro ⟨hx,h⟩
    exact ⟨hx,fun W hw => h W (mem_biUnion.mpr ⟨U,hu,hw⟩)⟩
  · rintro ⟨hx,h⟩
    refine ⟨hx,?_⟩
    intro W hw hxw
    obtain ⟨T,ht,hw⟩ := mem_biUnion.mp hw
    have he := same_part hp.1.1 hu ht hx ((block_spec hd T).2.2.2.1 W hw hxw)
    subst T
    exact h W hw hxw

theorem spare_eq {d : ℕ} (hd : 0 < d) {P : Parts α} (hp : Partition P) :
    spare d P = leftover (pack d P) := by
  ext x
  constructor
  · intro h
    obtain ⟨U,hu,hx⟩ := mem_biUnion.mp h
    exact ((local_left hd hp hu x).mpr hx).2
  · intro h
    obtain ⟨U,hu,hx⟩ := hp.2 x
    exact mem_biUnion.mpr ⟨U,hu,(local_left hd hp hu x).mp ⟨hx,h⟩⟩

theorem remainders {d : ℕ} (hd : 0 < d) {P : Parts α} (hp : Partition P) :
    (spare d P).card = ∑ U ∈ P, U.card % d := by
  unfold spare
  rw [card_biUnion]
  · exact sum_congr rfl fun U _ => tail_card _ _
  · intro U hu T ht hne
    exact disjoint_left.mpr fun x hx hy => hne (same_part hp.1.1 hu ht
      ((local_left hd hp hu x).mpr hx).1 ((local_left hd hp ht x).mpr hy).1)

structure Output (α : Type) where
  full : Parts α
  exceptional : Finset α
  size : ℕ

def assemble (d : ℕ) (P : Parts α) : Output α := ⟨pack d P,spare d P,d⟩

def Output.all (t : Output α) : Parts α :=
  if t.exceptional.Nonempty then insert t.exceptional t.full else t.full

def Exact (t : Output α) (P : Parts α) :=
  Proper t.full ∧ Uniform t.full t.size ∧ 0 < t.size ∧ Refines t.full P ∧
  t.exceptional = leftover t.full ∧
  t.full.card = ∑ U ∈ P, U.card / t.size ∧
  t.exceptional.card = ∑ U ∈ P, U.card % t.size ∧
  ∀ U ∈ P, ∀ x, x ∈ U ∧ x ∈ t.exceptional ↔ x ∈ tailSet t.size U

theorem assembled {d : ℕ} (hd : 0 < d) {P : Parts α} (hp : Partition P) :
    Exact (assemble d P) P := by
  obtain ⟨hp',hu,hr,hc⟩ := pack_spec hd hp
  refine ⟨hp',hu,hd,hr,spare_eq hd hp,hc,remainders hd hp,?_⟩
  intro U hU x
  simp only [assemble,spare_eq hd hp]
  exact local_left hd hp hU x

variable {P : Parts α} {t : Output α}
theorem Exact.balance (h : Exact t P) :
    t.exceptional.card + t.full.card * t.size = Fintype.card α := by
  rw [h.2.2.2.2.1]
  exact count_uniform t.full h.1.1 h.2.1

theorem Exact.missing (h : Exact t P) (x : α) :
    x ∈ t.exceptional ↔ ∀ U ∈ t.full, x ∉ U := by
  rw [h.2.2.2.2.1]
  simp [leftover]

theorem Exact.complete (h : Exact t P) : Partition t.all := by
  unfold Output.all
  split
  · next he =>
    refine ⟨⟨?_,?_⟩,?_⟩
    · rw [Separated,coe_insert,Set.pairwiseDisjoint_insert]
      exact ⟨h.1.1,fun W hw _ => disjoint_left.mpr fun x hx => (h.missing x).mp hx W hw⟩
    · intro W hw
      rcases mem_insert.mp hw with rfl | hW
      · exact he
      · exact h.1.2 W hW
    · intro x
      by_cases hx : x ∈ t.exceptional
      · exact ⟨_,mem_insert_self ..,hx⟩
      rw [h.missing] at hx
      push Not at hx
      obtain ⟨W,hw,hx⟩ := hx
      exact ⟨_,mem_insert_of_mem hw,hx⟩
  · next he =>
    refine ⟨h.1,?_⟩
    intro x
    have hx : x ∉ t.exceptional := fun hx => he ⟨x,hx⟩
    rw [h.missing] at hx
    push Not at hx
    exact hx

def width (n m k : ℕ) := n / (m*k) + 1

def refineOrdered (m : ℕ) (P : Parts α) :=
  assemble (width (Fintype.card α) m P.card) P

theorem ordered_spec [Nonempty α] (hp : Partition P) {m : ℕ} (hm : 0 < m) :
    let t := refineOrdered m P
    Exact t P ∧ t.full.card ≤ m*P.card ∧ t.exceptional.card * m ≤ Fintype.card α := by
  obtain ⟨x⟩ := ‹Nonempty α›
  obtain ⟨W,hw,_⟩ := hp.2 x
  have hk : 0 < P.card := card_pos.mpr ⟨W,hw⟩
  let n := Fintype.card α
  let q := n / (m * P.card)
  let t := refineOrdered m P
  have h : Exact t P := assembled (Nat.succ_pos q) hp
  refine ⟨h,?_,?_⟩
  · have hb : n < (q+1)*(m*P.card) :=
      (Nat.div_lt_iff_lt_mul (Nat.mul_pos hm hk)).mp (Nat.lt_succ_self q)
    change t.full.card ≤ m*P.card
    by_contra! bad
    have hle := Nat.mul_le_mul_right (q+1) bad.le
    rw [Nat.mul_comm (m*P.card)] at hle
    exact (not_le_of_gt hb) (hle.trans ((Nat.le_add_left _ _).trans_eq h.balance))
  · change t.exceptional.card * m ≤ n
    rw [h.2.2.2.2.2.2.1]
    calc
      _ ≤ (∑ _U ∈ P, q) * m := Nat.mul_le_mul_right _
        (sum_le_sum fun U _ => Nat.le_of_lt_succ (Nat.mod_lt U.card h.2.2.1))
      _ = P.card * q * m := by simp
      _ = q * (m*P.card) := by ring
      _ ≤ n := Nat.div_mul_le_self _ _
end Balanced
