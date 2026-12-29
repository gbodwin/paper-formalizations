prelude
import Forced
namespace Girth
open JointCover
variable {n N k q m d f b t : Nat}

/-- q is the reciprocal lower-bound constant, rounded up. -/
def Dense (k n q : Nat) :=
  ∃ G : List (Edge n), Simple G ∧ Above G (2*k) ∧ n^(k+1) ≤ (q*G.length)^k

def Lower (k N f q : Nat) :=
  ∃ B : List (Edge N), Simple B ∧ Forced B f (2*k-1) ∧
    ∀ H, FaultSpanner id B H f (2*k-1) →
      (min f N)^(k-1)*N^(k+1) ≤ (q*H.length)^k

theorem scale (hk : 0 < k) (h : n^(k+1) ≤ (q*m)^k) (d : Nat) :
    d^(k-1)*(n*d)^(k+1) ≤ (q*(m*(d*d)))^k := by
  rw [Nat.mul_pow n d, Nat.mul_left_comm,← Nat.pow_add,
    show k-1+(k+1) = 2*k by omega,Nat.pow_mul,Nat.pow_two,← Nat.mul_assoc q m,Nat.mul_pow (q*m)]
  exact Nat.mul_le_mul_right _ h

theorem exact_count (hk : 0 < k) (hn : 0 < n) (hf : 0 < f)
    (g : Dense k n q) :
    ∃ B : List (Edge (n*f)), Simple B ∧ Forced B f (2*k-1) ∧
      ∀ H, FaultSpanner id B H f (2*k-1) →
        f^(k-1)*(n*f)^(k+1) ≤ (q*H.length)^k := by
  obtain ⟨G,hs,hg,hb⟩ := g
  obtain ⟨B,hB,he,hF⟩ := finite_7_1 hn hf (Nat.le_refl _) (Nat.le_refl _) hk hs hg
  refine ⟨B,hB,hF,?_⟩
  intro H sp
  have h := (compulsory_size hB hF sp).1
  rw [he] at h
  exact Nat.le_trans (scale hk hb f) (Nat.pow_le_pow_left (Nat.mul_le_mul_left q h) k)

theorem pad_bound (hk : 0 < k) (hd : min f N ≤ 3*d) (hn : N ≤ 2*(n*d))
    (h : d^(k-1)*(n*d)^(k+1) ≤ (q*b)^k) :
    (min f N)^(k-1)*N^(k+1) ≤ (12*q*b)^k := by
  apply Nat.le_trans (Nat.mul_le_mul (Nat.pow_le_pow_left hd _) (Nat.pow_le_pow_left hn _))
  rw [Nat.mul_pow 3,Nat.mul_pow 2,Nat.mul_mul_mul_comm,
    Nat.mul_assoc 12,Nat.mul_pow 12]
  apply Nat.mul_le_mul _ h
  have h1 := Nat.pow_le_pow_right (n := 3) (by decide) (by omega : k-1 ≤ k)
  have h2 := Nat.pow_le_pow_right (n := 2) (by decide) (by omega : k+1 ≤ 2*k)
  rw [Nat.pow_mul] at h2
  exact Nat.le_trans (Nat.mul_le_mul h1 h2) (Nat.le_of_eq (by rw [← Nat.mul_pow]))

theorem pack (hN : 2 ≤ N) (hf : 0 < f) :
    ∃ d n, 0 < d ∧ d ≤ f ∧ 2 ≤ n ∧ n*d ≤ N ∧ min f N ≤ 3*d ∧ N ≤ 2*(n*d) := by
  let d := min f (N/2)
  have hd : 0 < d := by unfold d; omega
  have hn : 2 ≤ N/d := (Nat.le_div_iff_mul_le hd).mpr (by unfold d; omega)
  have hle := (Nat.le_div_iff_mul_le hd).mp hn
  have hbig := Nat.mul_le_mul_right d hn
  have he := Nat.div_add_mod N d
  rw [Nat.mul_comm] at he
  have hlo := Nat.mod_lt N hd
  exact ⟨d,N/d,hd,Nat.min_le_left _ _,hn,Nat.div_mul_le_self _ _,
    by unfold d; omega,by omega⟩

/-- The floor and isolation losses are absolute and independent of k. -/
theorem padded (hk : 0 < k) (hN : 2 ≤ N) (hf : 0 < f)
    (g : ∀ n, 2 ≤ n → Dense k n q) :
    Lower k N f (12*q) := by
  obtain ⟨d,n,hd,hdf,hn,hsp,hd',hn'⟩ := pack hN hf
  obtain ⟨G,hs,hg,hb⟩ := g n hn
  obtain ⟨B,hB,he,hF⟩ := finite_7_1 (by omega : 0 < n) hd hsp hdf hk hs hg
  refine ⟨B,hB,hF,?_⟩
  intro H sp
  have h := (compulsory_size hB hF sp).1
  rw [he] at h
  exact pad_bound hk hd' hn' (Nat.le_trans (scale hk hb d)
    (Nat.pow_le_pow_left (Nat.mul_le_mul_left q h) k))
end Girth
