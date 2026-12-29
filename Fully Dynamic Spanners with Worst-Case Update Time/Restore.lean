import RestoreScale
namespace DynamicSpanners.Restore
open Regroup Regroup.Link Finset
variable {V : Type*} [LinearOrder V] [Fintype V]

/-- The grouped guarantee with a declared degree bound, overlapping whole-neighborhood
windows, shared representatives and a corrected size formula. -/
theorem lemma43 {K d D T : ℕ} (kp : 0<K) {E : ℕ → V × V} (g : Legal D T E)
    (p : ℕ) (n2 : 2 ≤ Fintype.card V) (l : T ≤ 4*(Fintype.card V)^2) :
    let n := Fintype.card V
    let x := rounds p n
    let U := tapes V (x*(n+1))
    (∀ (xs : List V) (i : ℕ), i<T →
      Single (tail K d D E (i+1)) ∧ Sub (tail K d D E (i+1)) (graph E (i+1)) ∧
      Degree (tail K d D E (i+1)) (D*d/K) ∧ edits (tail K d D E i) (tail K d D E (i+1)) ≤ 3 ∧
      work K d D x E xs i ≤ 1106*K) ∧
    n^p*(bad U fun xs => ∀ i<T, Correct K d D x E xs (i+1)).card ≤ U.card :=
  ⟨upkeep kp g _,simultaneous kp g p n2 l⟩

/-- In this regime the original asymptotic bound needs no extra summand. -/
theorem printed {K d D T i x : ℕ} (kp : 0<K) (kk : K≤D) (dn : d≤Fintype.card V)
    (h : d^2 ≤ Fintype.card V*x^2) {E : ℕ → V × V} (g : Legal D T E)
    (l : i ≤ T) {xs : List V} (a : Correct K d D x E xs i) :
    (front K d D x E xs i).card * K * d^2 ≤ 7*D*(Fintype.card V)^2*x^2 :=
  (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ a.2.1)).trans
    (absorbed kp kk dn (count (g i l).2) h)

/-- Setting the block size to the declared outdegree bound. -/
theorem lemma36 {D d T i x : ℕ} (dp : 0<D) (dn : d≤Fintype.card V)
    {E : ℕ → V × V} (g : Legal D T E) (l : i<T) {xs : List V}
    (a : Correct D d D x E xs (i+1)) :
    let n := Fintype.card V
    Degree (tail D d D E (i+1)) d ∧
    (front D d D x E xs (i+1)).card * d^2 ≤ 3*n*d^2 + 4*n^2*x^2 := by
  have deg := (upkeep (d:=d) dp g x xs i l).2.2.1
  rw [Nat.mul_comm D d,Nat.mul_div_cancel _ dp] at deg
  exact ⟨deg,(Nat.mul_le_mul_right _ a.2.1).trans (version36 (g _ l).2 dp dn)⟩

/-- Keeping the sparse residual gives an ordinary five-spanner, with the sharper
outdegree charge d even if the declared input bound far exceeds K. -/
theorem finish {K d D T i x : ℕ} (kp : 0<K) (dk : d<K)
    {E : ℕ → V × V} (g : Legal D T E) (l : i≤T) {xs : List V}
    (a : Correct K d D x E xs i) :
    let n := Fintype.card V
    let H := front K d D x E xs i ∪ tail K d D E i
    Spanner 5 (graph E i) H ∧ H.card ≤ Budget n (graph E i).card K d D x + n*d := by
  have h : Paid (threshold K d D) (graph E i) (tail K d D E i) := by
    rw [tail,ite_eq_right (not_le.mpr dk)]
    exact paid_ok kp _ E i (fun j m => (g j (m.trans l)).1)
  exact ⟨adjacency (sub_union a.1 h.1.2.1)
    (splice a.2.2 (fun _ _ e => ⟨1,by decide,.step e (.nil _)⟩)),
    (card_union_le ..).trans (Nat.add_le_add a.2.1
      ((count h.1.2.2).trans (Nat.mul_le_mul_left _ (min_le_left ..))))⟩
end DynamicSpanners.Restore
