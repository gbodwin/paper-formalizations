import Compact

namespace Balanced
open Notes Certified Finset
variable {n : ℕ} {P : Parts (V n)} {d : ℕ}

def charges (d : ℕ) (P : Parts (V n)) := ∑ U ∈ P, (emit d U).2
def payloads (s : Multiset (Packet n)) := (s.map Packet.payload).sum
def storage (s : Multiset (Packet n)) := 1 + (s.map Packet.words).sum

theorem mass_eq (hp : Partition P) : ∑ U ∈ P, U.card = n := by
  have ha : P.biUnion id = univ := by
    ext x
    simp only [mem_biUnion,id_eq,mem_univ,iff_true]
    exact hp.2 x
  have h := card_biUnion hp.1.1
  rw [ha] at h
  simpa [V] using h.symm

theorem parts_le (hp : Partition P) : P.card ≤ n := by
  calc
    _ = ∑ _ ∈ P, 1 := by simp
    _ ≤ ∑ U ∈ P, U.card := sum_le_sum fun U hu => card_pos.mpr (hp.1.2 U hu)
    _ = n := mass_eq hp

theorem compact_payload (hp : Partition P) (d : ℕ) : payloads (stream d P) = n := by
  refine Eq.trans ?_ (mass_eq hp)
  rw [payloads,stream,Multiset.map_map]
  change ∑ U ∈ P, (emit d U).1.payload = _
  exact sum_congr rfl fun U _ => (emit_spec _ _).2.2.2.1

theorem storage_formula (hp : Partition P) (hd : 0 < d) :
    storage (stream d P) = 1 + (2 * P.card + (pack d P).card + n) := by
  rw [storage,stream,Multiset.map_map]
  congr 1
  change ∑ U ∈ P, (emit d U).1.words = _
  simp only [Packet.words,(emit_spec _ _).2.2.2.2.1,(emit_spec _ _).2.2.2.1,
    sum_add_distrib,mass_eq hp,(pack_spec hd hp).2.2.2]
  simp [Nat.mul_comm]

theorem charges_formula (hp : Partition P) (hd : 0 < d) :
    charges d P = n*(n+P.card) + (P.card + (pack d P).card * (2*d+1)) := by
  simp only [charges,(emit_spec _ _).2.2.2.2.2,sum_add_distrib,← mul_sum,← sum_mul,
    mass_eq hp,(pack_spec hd hp).2.2.2]
  simp

theorem assembly_bounds (hp : Partition P) (hd : 0 < d) :
    charges d P ≤ 2*n^2+4*n ∧ storage (stream d P) ≤ 1+4*n ∧
    payloads (stream d P) = n := by
  have h := (assembled hd hp).balance
  simp only [assemble,V,Fintype.card_fin] at h
  have hm := Nat.mul_le_mul_left (pack d P).card (show 1 ≤ d from hd)
  rw [Nat.mul_one] at hm
  have hc := parts_le hp
  have hK : (pack d P).card*d ≤ n := by omega
  have hk := hm.trans hK
  rw [charges_formula hp hd,storage_formula hp hd]
  refine ⟨?_,by omega,compact_payload hp _⟩
  nlinarith [Nat.mul_le_mul_left n hc]

theorem compact_bounds (E : EdgeList n) {e : ℚ} (he : 0 < e) :
    let x := compact E e
    charges x.1 (parent E e).classes ≤ 2*n^2+4*n ∧
    storage x.2 ≤ 1+4*n ∧ payloads x.2 = n :=
  assembly_bounds (parent_valid E he).1 (Nat.succ_pos _)
end Balanced
