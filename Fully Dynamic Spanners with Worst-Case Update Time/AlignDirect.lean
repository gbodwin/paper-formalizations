import AlignBalance
namespace DynamicSpanners.Align
open Regroup Regroup.Link Restore Finset
variable {V : Type*} [LinearOrder V] [Fintype V]

/-- The current graph is read directly from the maintained postings and paid edges. -/
theorem direct42 {E : ℕ → V × V} (h : Valid E) (n2 : 2≤Fintype.card V)
    (p : ℕ) (I : Finset ℕ) (l : I.card ≤ 4*(Fintype.card V)^2) :
    let n := Fintype.card V
    let x := rounds p n
    let d := radius (n*x)
    let K := window n d
    let U := tapes V (x*(n+1))
    n*x ≤ d^2 ∧ d^2 ≤ 4*(n*x) ∧
    (∀ xs i, work3 K d n x E xs i ≤ 1308*d) ∧
    n^p*(bad U fun xs => ∀ i ∈ I,
      Spanner 3 (graph E i) (span3 K d n x E xs i) ∧
      (span3 K d n x E xs i).card ≤ 6*n*d).card ≤ U.card := by
  intro n x d K U
  have xp : 0<x := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
  have np : 0<n := lt_of_lt_of_le (by decide) n2
  obtain ⟨dp,b,f⟩ := radius_ok (Nat.mul_pos np xp)
  have kp : 0<K := lt_min np (Nat.mul_pos (by decide) dp)
  refine ⟨b,f,?_,observed n2 l _ ?_⟩
  · intro xs i
    have a := (step (d:=d) kp (legal h (i+1)) x xs i (Nat.lt_succ_self _)).2.2.2.2
    exact a.trans ((Nat.mul_le_mul_left 654 (min_le_right ..)).trans (le_of_eq (by ring)))
  · intro i
    exact (point3 (d:=d) kp (legal h i) x i le_rfl).weaken fun _ a => short3 dp xp b h a

def span5 (K d D x : ℕ) (E : ℕ → V × V) (xs : List V) (i : ℕ) :=
  front K d D x E xs i ∪ tail K d D E i

theorem size45 {n d m x : ℕ} (dp : 0<d) (dn : d<n) (g : m≤n*n) (b : n ≤ d^2) :
    Budget n m (window n d) d n x + n*d ≤ 4*n*d + (2*d*x)^2 := by
  let K := window n d
  have dk : d<K := by unfold K window;omega
  have kp : 0<K := by omega
  have q : n/(d+1) ≤ d := by
    apply Nat.le_of_mul_le_mul_right _ dp
    rw [←Nat.pow_two]
    exact ((Nat.mul_le_mul_left _ (Nat.le_succ _)).trans (Nat.div_mul_le_self ..)).trans b
  have f : draws n x d ≤ 2*d*x := by
    rw [draws,block,Nat.mul_comm x]
    exact Nat.mul_le_mul_right _ (by omega)
  have z : 2*m/K ≤ 2*n*d := by
    apply Nat.le_of_mul_le_mul_right _ kp
    apply (Nat.div_mul_le_self ..).trans
    apply (Nat.mul_le_mul_left _ g).trans
    rw [←Nat.mul_assoc, Nat.mul_assoc (2*n)]
    exact Nat.mul_le_mul_left _ (b.trans (by rw [Nat.pow_two];exact Nat.mul_le_mul_left _ dk.le))
  rw [Budget,same kp (min_le_left ..)]
  apply (Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add (Nat.le_mul_of_pos_right n dp) z)
    (Nat.pow_le_pow_left f 2)) (n*d)).trans
  exact le_of_eq (by ring)

theorem short5 {E : ℕ → V × V} {i d x : ℕ}
    (dp : 0<d) (b : Fintype.card V ≤ d^2) (h : Valid E) {xs : List V}
    (a : Correct (window (Fintype.card V) d) d (Fintype.card V) x E xs i) :
    let n := Fintype.card V
    let H := span5 (window n d) d n x E xs i
    Spanner 5 (graph E i) H ∧ H.card ≤ 4*n*d + (2*d*x)^2 := by
  intro n H
  have g := legal h i
  have c := Restore.count (g i le_rfl).2
  by_cases dn : d<n
  · have dk : d<window n d := by unfold window;omega
    have r := finish (lt_trans dp dk) dk g le_rfl a
    exact ⟨r.1,r.2.trans (size45 dp dn c b)⟩
  · have le : window n d ≤ d := (min_le_left ..).trans (by omega)
    have eq : H = graph E i := by simp only [H,span5,front,tail,ite_eq_left le,empty_union]
    rw [eq]
    exact ⟨adjacency (fun _ _ e => e) (fun _ _ e => ⟨1,by decide,.step e (.nil _)⟩),
      (c.trans ((Nat.mul_le_mul_left n (by omega : n≤d)).trans
        (Nat.mul_le_mul_right d (Nat.le_mul_of_pos_left _ (by decide))))).trans (Nat.le_add_right ..)⟩
theorem direct45 {E : ℕ → V × V} (h : Valid E) (n2 : 2≤Fintype.card V)
    (p : ℕ) (I : Finset ℕ) (l : I.card ≤ 4*(Fintype.card V)^2) :
    let n := Fintype.card V
    let x := rounds p n
    let d := radius n
    let K := window n d
    let U := tapes V (x*(n+1))
    n ≤ d^2 ∧ d^2 ≤ 4*n ∧
    (∀ xs i, work K d n x E xs i ≤ 2212*d) ∧
    n^p*(bad U fun xs => ∀ i ∈ I,
      Spanner 5 (graph E i) (span5 K d n x E xs i) ∧
      (span5 K d n x E xs i).card ≤ 4*n*d + (2*d*x)^2).card ≤ U.card := by
  intro n x d K U
  have np : 0<n := lt_of_lt_of_le (by decide) n2
  obtain ⟨dp,b,f⟩ := radius_ok np
  have kp : 0<K := lt_min np (Nat.mul_pos (by decide) dp)
  refine ⟨b,f,?_,observed n2 l _ ?_⟩
  · intro xs i
    have a := (upkeep (d:=d) kp (legal h (i+1)) x xs i (Nat.lt_succ_self _)).2.2.2.2
    exact a.trans ((Nat.mul_le_mul_left 1106 (min_le_right ..)).trans (le_of_eq (by ring)))
  · intro i
    exact (point (d:=d) kp (legal h i) x i le_rfl).weaken fun _ a => short5 dp b h a
end DynamicSpanners.Align
