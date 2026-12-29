import Spanning.Setup

namespace Spanning.RAM
open Random Random.Port
variable {n : ℕ}

def largest (n : ℕ) := 2^(height n+3)-1

theorem max_key (n : ℕ) : 2^height n ≤ largest n := by
  have p := Nat.two_pow_pos (height n)
  rw [largest,pow_add]
  omega

theorem max_pointer (hn : 2 ≤ n) :
    (n+Nat.clog 2 n)*(height n+1) ≤ largest n := by
  let L := Nat.clog 2 n
  have lp : 0 < L := Nat.clog_pos (by decide) hn
  have le : L ≤ n := (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr
    Nat.lt_two_pow_self.le
  have large : n ≤ 2^L := Nat.le_pow_clog (by decide) _
  have p : 0 < 2^L * 2^L := Nat.mul_pos (Nat.two_pow_pos _) (Nat.two_pow_pos _)
  have h : height n = L+L := rfl
  have a : n+L ≤ 2*2^L := by omega
  have b : height n+1 ≤ 3*2^L := by omega
  refine (Nat.mul_le_mul a b).trans ?_
  rw [largest,h,pow_add,pow_add]
  have r : 2*2^L * (3*2^L) = 6*(2^L*2^L) := by ring
  omega

/-- For a cached height, seven input operations, the indicated route
and one final OR suffice. Ordinary mode adds matrix access and AND. -/
def Readable (d : Local n) :=
  n ≤ largest n ∧
  setup.length+(route (height n)).length+1 = 5*height n+9 ∧
  ∀ u v, initSafe d u v (largest n) setup (initial u v) ∧
    Safe d.mem (largest n) (route (height n)) (startRegs d u v) ∧
    answer d u v = (d.promised u v).1 ∧
    ∀ I, ordinaryAnswer d I u v = (d.ordinary I u v).1

theorem readable_of_addressable (hn : 2 ≤ n) {x : Result n}
    (a : Addressable ((n+Nat.clog 2 n)*(height n+1)) x) : Readable x.code := by
  obtain ⟨cap,t,h⟩ := a
  have a := cap.trans (max_pointer hn)
  have l : n ≤ 2^height n :=
    (Nat.le_pow_clog (by decide : 1 < 2) n).trans
      (Nat.pow_le_pow_right (by decide) (Nat.le_add_right ..))
  refine ⟨l.trans (max_key _),?_,?_⟩
  · rw [route_length,show setup.length = 7 from rfl]
    omega
  intro u v
  refine ⟨setup_safe _ _ _ _ (max_key _),?_,answer_eq ..,fun I => ordinaryAnswer_eq ..⟩
  apply route_safe (t := t) h
  exact ⟨a,le_rfl,(fits (key u v)).le.trans (max_key _),Nat.zero_le 1,Nat.zero_le _,Nat.zero_le _⟩

theorem decoder_safe (hn : 2 ≤ n) (R : ℕ) (a : Tape n (Nat.clog 2 n) R)
    (I : Input n) {x : Result n}
    (ok : ((protocol hn (Nat.clog 2 n) R a).run I).1 = some x) :
    Readable x.code :=
  readable_of_addressable hn (protocol_safe hn _ _ a I ok)

end Spanning.RAM
