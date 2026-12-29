import AlignChance
namespace DynamicSpanners.Align
open Regroup Regroup.Link Restore Finset

theorem same {K D : ℕ} (kp : 0<K) (kk : K≤D) (d : ℕ) : threshold K d D = d :=
  min_eq_left ((Nat.le_div_iff_mul_le kp).mpr
    ((Nat.mul_comm ..).le.trans (Nat.mul_le_mul_right d kk)))

theorem scale3 {n K d m D x : ℕ} (kp : 0<K) (kk : K≤D) (dn : d≤n) (b : m≤n*D)
    (xp : 0<x) : limit3 n m K d D x * K * d ≤ 5*D*n^2*x := by
  have cost : (n+2*m/K)*K ≤ 3*D*n := by
    rw [Nat.add_mul]
    apply (Nat.add_le_add (Nat.mul_le_mul_left n kk)
      ((Nat.div_mul_le_self ..).trans (Nat.mul_le_mul_left 2 b))).trans
    exact le_of_eq (by ring)
  have len : draws n x d * d ≤ 2*n*x := by
    have f : n/(d+1)*d ≤ n := (Nat.mul_le_mul_left _ (Nat.le_succ _)).trans (Nat.div_mul_le_self ..)
    rw [draws,block,Nat.mul_assoc,Nat.succ_mul]
    exact (Nat.mul_le_mul_left _ (Nat.add_le_add f dn)).trans (le_of_eq (by ring))
  rw [limit3,same kp kk,Nat.add_mul,Nat.add_mul]
  calc
    _ = (n+2*m/K)*K*d + (draws n x d*d)*n*K := by ring
    _ ≤ 3*D*n*(n*x) + (2*n*x)*n*D :=
      Nat.add_le_add (Nat.mul_le_mul cost (dn.trans (Nat.le_mul_of_pos_right _ xp)))
        (Nat.mul_le_mul (Nat.mul_le_mul_right _ len) kk)
    _ = _ := by ring

variable {V : Type*} [LinearOrder V] [Fintype V]

theorem printed41 {K d D T i x : ℕ} (kp : 0<K) (kk : K≤D) (dn : d≤Fintype.card V)
    (xp : 0<x) {E : ℕ → V × V} (g : Legal D T E) (l : i≤T)
    {xs : List V} (a : Pass K d D x E xs i) :
    (front3 K d D x E xs i).card * K * d ≤ 5*D*(Fintype.card V)^2*x :=
  (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ a.2.1)).trans
    (scale3 kp kk dn (Restore.count (g i l).2) xp)

def span3 (K d D x : ℕ) (E : ℕ → V × V) (xs : List V) (i : ℕ) :=
  front3 K d D x E xs i ∪ tail K d D E i

theorem finish3 {K d D T i x : ℕ} (kp : 0<K) (dk : d<K)
    {E : ℕ → V × V} (g : Legal D T E) (l : i≤T) {xs : List V}
    (a : Pass K d D x E xs i) :
    let n := Fintype.card V
    let H := span3 K d D x E xs i
    Spanner 3 (graph E i) H ∧ H.card ≤ limit3 n (graph E i).card K d D x + n*d := by
  have h : Paid (threshold K d D) (graph E i) (tail K d D E i) := by
    rw [tail,ite_eq_right (not_le.mpr dk)]
    exact paid_ok kp _ E i (fun j m => (g j (m.trans l)).1)
  exact ⟨adjacency (sub_union a.1 h.1.2.1)
    (splice a.2.2 (fun _ _ e => ⟨1,by decide,.step e (.nil _)⟩)),
    (card_union_le ..).trans (Nat.add_le_add a.2.1
      ((Restore.count h.1.2.2).trans (Nat.mul_le_mul_left _ (min_le_left ..))))⟩

end DynamicSpanners.Align
