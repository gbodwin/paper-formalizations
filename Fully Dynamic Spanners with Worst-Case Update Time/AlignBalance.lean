import AlignScale
namespace DynamicSpanners.Align
open Regroup Regroup.Link Restore Finset

def radius (z : ℕ) := z.sqrt+1
def window (n d : ℕ) := min n (2*d)

theorem radius_ok {z : ℕ} (zp : 0<z) :
    0<radius z ∧ z≤radius z^2 ∧ radius z^2≤4*z := by
  have h := Nat.sqrt_pos.mpr zp
  refine ⟨Nat.succ_pos _,(Nat.lt_succ_sqrt' _).le,?_⟩
  apply (Nat.pow_le_pow_left (by unfold radius;omega : radius z ≤ 2*z.sqrt) 2).trans
  rw [Nat.mul_pow,Nat.pow_two z.sqrt]
  exact Nat.mul_le_mul_left _ (Nat.sqrt_le _)

theorem size41 {n d m x : ℕ} (dp : 0<d) (dn : d<n) (xp : 0<x) (g : m≤n*n) (b : n*x ≤ d^2) :
    limit3 n m (window n d) d n x + n*d ≤ 6*n*d := by
  let K := window n d
  have dk : d<K := by unfold K window;omega
  have kp : 0<K := by omega
  have le : n ≤ d^2 := (Nat.le_mul_of_pos_right _ xp).trans b
  have xd : x ≤ d := by
    apply Nat.le_of_mul_le_mul_left _ dp
    rw [←Nat.pow_two d]
    exact (Nat.mul_le_mul_right _ dn.le).trans b
  have q : x*(n/(d+1)) ≤ d := by
    apply Nat.le_of_mul_le_mul_right _ dp
    rw [Nat.mul_assoc,←Nat.pow_two]
    exact (Nat.mul_le_mul_left x ((Nat.mul_le_mul_left _ (Nat.le_succ _)).trans
      (Nat.div_mul_le_self ..))).trans ((Nat.mul_comm ..).le.trans b)
  have f : draws n x d ≤ 2*d := by rw [draws,block,Nat.mul_add,Nat.mul_one]; omega
  have z : 2*m/K ≤ 2*n*d := by
    apply Nat.le_of_mul_le_mul_right _ kp
    apply (Nat.div_mul_le_self ..).trans
    apply (Nat.mul_le_mul_left _ g).trans
    rw [←Nat.mul_assoc, Nat.mul_assoc (2*n)]
    exact Nat.mul_le_mul_left _ (le.trans (by rw [Nat.pow_two]; exact Nat.mul_le_mul_left _ dk.le))
  rw [limit3,same kp (min_le_left ..)]
  apply (Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add (Nat.le_mul_of_pos_right n dp) z)
    (Nat.mul_le_mul_right n f)) (n*d)).trans
  exact le_of_eq (by ring)

variable {V : Type*} [LinearOrder V] [Fintype V]

def Valid (E : ℕ → V × V) := ∀ i, Single (graph E i)
theorem legal {E : ℕ → V × V} (h : Valid E) (T : ℕ) : Legal (Fintype.card V) T E :=
  fun i _ => ⟨h i,fun _ => card_le_univ _⟩

theorem short3 {E : ℕ → V × V} {i d x : ℕ}
    (dp : 0<d) (xp : 0<x) (b : Fintype.card V*x ≤ d^2) (h : Valid E) {xs : List V}
    (a : Pass (window (Fintype.card V) d) d (Fintype.card V) x E xs i) :
    let n := Fintype.card V
    let H := span3 (window n d) d n x E xs i
    Spanner 3 (graph E i) H ∧ H.card ≤ 6*n*d := by
  intro n H
  have g := legal h i
  have c := Restore.count (g i le_rfl).2
  by_cases dn : d<n
  · have dk : d<window n d := by unfold window;omega
    have r := finish3 (lt_trans dp dk) dk g le_rfl a
    exact ⟨r.1,r.2.trans (size41 dp dn xp c b)⟩
  · have le : window n d ≤ d := (min_le_left ..).trans (by omega)
    have eq : H = graph E i := by simp only [H,span3,front3,tail,ite_eq_left le,empty_union]
    rw [eq]
    exact ⟨adjacency (fun _ _ e => e) (fun _ _ e => ⟨1,by decide,.step e (.nil _)⟩),
      c.trans ((Nat.mul_le_mul_left n (by omega : n≤d)).trans
        (Nat.mul_le_mul_right d (Nat.le_mul_of_pos_left _ (by decide))))⟩
end DynamicSpanners.Align
