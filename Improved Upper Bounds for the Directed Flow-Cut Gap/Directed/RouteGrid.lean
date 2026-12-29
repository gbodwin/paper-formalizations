import Directed.RouteWork
namespace Directed.Routes
open Finset Potential
variable {V : Type} [Fintype V] [LinearOrder V] {G : V → V → Prop} [DecidableRel G]
    {U : Finset V} {a b : V} {B : ℚ} {f : V × V → ℚ} {R : ℚ} {x : V → ℚ}

open Height
def scaled (m D : ℕ) (q : ℚ) := ∃ i : ℕ, i ≤ 2^m ∧ q*D = (i:ℚ)

theorem common {I : Type} (T : Finset I) (z : I → ℚ) {m : ℕ}
    (n : ∀ i, 0 ≤ z i) (s : ∀ i, Small m (z i)) :
    ∃ D : ℕ, 0 < D ∧ D ≤ 2^(T.card*m) ∧ ∀ i ∈ T, scaled (T.card*m) D (z i) := by
  classical
  induction T using Finset.induction_on with
  | empty => exact ⟨1,by decide,by simp,by simp⟩
  | @insert i T u ih =>
    obtain ⟨D,h,l,g⟩ := ih
    rw [card_insert_of_notMem u,Nat.succ_mul,pow_add]
    have p := (z i).den_pos
    refine ⟨D*(z i).den,Nat.mul_pos h p,Nat.mul_le_mul l (s i).2,?_⟩
    intro j hj
    rcases mem_insert.mp hj with rfl|e
    · refine ⟨D*(z j).num.natAbs,by rw [pow_add]; exact Nat.mul_le_mul l (s j).1,?_⟩
      have eq : z j * (z j).den = ((z j).num.natAbs:ℚ) := by
        conv_rhs => rw [← Int.cast_natCast,Int.natAbs_of_nonneg (Rat.num_nonneg.mpr (n j))]
        exact (eq_div_iff (by positivity)).mp (Rat.num_div_den (z j)).symm
      rw [Nat.cast_mul,Nat.cast_mul,← eq]; ring
    obtain ⟨a',le,e'⟩ := g j e
    refine ⟨a'*(z i).den,by rw [pow_add]; exact Nat.mul_le_mul le (s i).2,?_⟩
    rw [Nat.cast_mul,Nat.cast_mul,← mul_assoc,e']

theorem scaled.sub {m D : ℕ} {u v : ℚ} (p : scaled m D u) (q : scaled m D v)
    (h : v ≤ u) : scaled m D (u-v) := by
  obtain ⟨i,hi,e⟩ := p
  obtain ⟨j,_,z⟩ := q
  have le : j ≤ i := by
    have b := mul_le_mul_of_nonneg_right h (Nat.cast_nonneg (α:=ℚ) D)
    rw [e,z] at b
    exact_mod_cast b
  exact ⟨i-j,(Nat.sub_le ..).trans hi,by rw [sub_mul,e,z,Nat.cast_sub le]⟩

def spanBits (n k : ℕ) := (n^2+1)*(k+n*(k+1)+1)
def start (f : V × V → ℚ) (R : ℚ) : Option (V × V) → ℚ
  | none => max R 0
  | some e => f e

theorem scaled_start {y : Potential.Row V → ℚ} {k : ℕ}
    (v : LP.Dual (matrix G U b) cost y) (s : ∀ i, Small k (y i)) (a : V) :
    let m := spanBits (Fintype.card V) k
    ∃ D : ℕ, 0 < D ∧ D ≤ 2^m ∧ ∀ i, scaled m D (start (flow G U y) (goal G a y) i) := by
  let n := Fintype.card V
  let z := start (flow G U y) (goal G a y)
  have nn : ∀ i, 0 ≤ z i := by
    rintro (_|e)
    · exact le_max_right ..
    exact (funded (a:=a) v).nn e
  have h : ∀ i, Small (k+n*(k+1)+1) (z i) := by
    rintro (_|e)
    · simp only [z,start]
      rcases max_choice (goal G a y) 0 with e|e
      · rw [e,goal,sub_eq_add_neg]
        apply (s _).add
        apply Small.neg
        have le (i : V) : Small k (limit G a i * supply y i) := by
          unfold limit
          split
          · rw [zero_mul]; exact zero k
          rw [one_mul]; exact s _
        simpa only [card_univ] using small_sum univ _ (fun i _ => le i)
      rw [e]; exact zero _
    simp only [z,start,flow]
    split
    · exact (s _).mono (by omega)
    exact zero _
  simpa only [card_univ,Fintype.card_option,Fintype.card_prod,mem_univ,forall_const,
    spanBits,n,sq] using common univ z nn h
end Directed.Routes
