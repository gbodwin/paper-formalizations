import MLWAS.CubeSearch
namespace MLWAS.Continuous.Cube
open Finset
noncomputable section
open scoped Classical
open Repair (hits bits imageOf avoids smallSets small_count small_mem pow_bits avoid_card
  hits_le in_avoid repeat_bound union_bound hubBits sample_size sample_sub Weights)
variable {V : Type} {G : Continuous.Graph V} {H F K : Edges V} {x y z : V}
  {S : Finset V} {d t i j : ℝ} {a b k c N : ℕ} {D : Trip G}

variable [Fintype V] {p : Size V}

def logs (V : Type) [Fintype V] := 16*alphabet V + 40*hubBits V

theorem result_spec (r : Result G p S H) :
    Spans G H (2*G.W) S ∧ ∀ K, Spans G K (2*G.W) S →
      H.card ≤ logs V * (p.k*p.k) * K.card := by
  rcases r with ⟨a,rfl⟩|⟨a,g,_,loss,t,_,w,_,u,rfl,valid⟩
  · exact ⟨trivial_level a,by simp⟩
  refine ⟨valid,?_⟩
  intro K ok
  have gc : g ≤ K.card := by
    by_contra! h
    have l := loss K.card (nontrivial_cost a ok) h
    exact (loss_bound (nontrivial_cost a (input_ok G S)) l ok).false
  apply (finish_size ..).trans
  apply le_trans (Nat.add_le_add (Nat.add_le_add (sample_size (pick G w) u) le_rfl) le_rfl)
  unfold samples logs
  have act := active_lower ok
  calc
    _ ≤ 2*(8*K.card)*(alphabet V*(p.k*p.k)) +
      4*hubBits V*(p.k*p.k)*(2*K.card) + hubBits V*(16*K.card)*(2*(p.k*p.k)) := by gcongr
    _ = _ := by ring

def available (n k : ℕ) := 0 < k ∧ n ≤ k*k*k
theorem exists_size (n : ℕ) : ∃ k, available n k := by
  refine ⟨n+1,Nat.succ_pos _,?_⟩
  have a : n+1 ≤ (n+1)*(n+1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  exact (Nat.le_succ _).trans (a.trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)))

def tunedSize (V : Type) [Fintype V] : Size V :=
  ⟨Nat.find (exists_size (Fintype.card V)),(Nat.find_spec (exists_size _)).1,
    (Nat.find_spec (exists_size _)).2⟩

theorem round_cube (V : Type) [Fintype V] (pos : 0 < Fintype.card V) :
    (tunedSize V).k * (tunedSize V).k * (tunedSize V).k ≤ 8*Fintype.card V := by
  let k := (tunedSize V).k
  change k*k*k ≤ _
  have b : 0 < k := (tunedSize V).pos
  by_cases h : k = 1
  · rw [h]; omega
  have l : k-1 < k := by omega
  have u : ¬available (Fintype.card V) (k-1) := Nat.find_min (exists_size _) l
  have small : (k-1)*(k-1)*(k-1) ≤ Fintype.card V := by
    unfold available at u
    omega
  have e : k ≤ 2*(k-1) := by omega
  apply (Nat.mul_le_mul (Nat.mul_le_mul e e) e).trans
  convert Nat.mul_le_mul_left 8 small using 1; ring

variable {T : ℕ → Finset V} {L : ℕ} {R f : ℕ → Edges V}

theorem bound (nested : Antitone T)
    (out : ∀ i < L, Result G p (T i) (f i))
    (ok : Feasible (network G T nested) L R) :
    Feasible (network G T nested) L (rounding L f) ∧
    cost L (rounding L f) ≤ 4 * logs V * (p.k*p.k) * cost L R := by
  obtain ⟨a,b⟩ := approx_round (P := network G T nested) (L := L)
    (q := ((logs V*(p.k*p.k) : ℕ) : ℝ)) (by positivity)
    (f := f) (fun i hi => (result_spec (out i hi)).1)
    (fun i hi H h => by exact_mod_cast (result_spec (out i hi)).2 H h) ok
  rw [mul_assoc 4 (logs V) (p.k*p.k)]
  exact ⟨a,by exact_mod_cast b⟩

theorem five (G : Graph V) (nested : Antitone T) (L : ℕ) :
    let k := (tunedSize V).k
    ∃ f, (∀ i < L, Result G (tunedSize V) (T i) (f i)) ∧
      Feasible (network G T nested) L (rounding L f) ∧
      ∀ R, Feasible (network G T nested) L R →
        cost L (rounding L f) ≤ 4*logs V*(k*k)*cost L R ∧
        ((T 0).card ≤ k*k → (cost L (rounding L f):ℝ)*Real.sqrt (T 0).card ≤
          32*logs V*Fintype.card V*cost L R) := by
  let k := (tunedSize V).k
  let f := fun i => (result_exists G (tunedSize V) (T i)).choose
  have out : ∀ i < L, Result G (tunedSize V) (T i) (f i) :=
    fun i _ => (result_exists G (tunedSize V) (T i)).choose_spec
  refine ⟨f,out,round_valid (fun i hi => (result_spec (out i hi)).1),?_⟩
  intro R ok
  have h := (bound nested out ok).2
  refine ⟨h,?_⟩
  intro sm
  by_cases z : Fintype.card V = 0
  · have e : (T 0).card = 0 := Nat.eq_zero_of_le_zero ((card_le_univ _).trans z.le)
    simp [e,z]
  have low : Real.sqrt (T 0).card ≤ k := by
    rw [Real.sqrt_le_iff]; refine ⟨by positivity,?_⟩
    rw [sq]; exact_mod_cast sm
  have u : cost L (rounding L f) * k ≤ 32*logs V*Fintype.card V*cost L R := by
    apply (Nat.mul_le_mul_right _ h).trans
    unfold k
    convert Nat.mul_le_mul_left (4*logs V*cost L R) (round_cube V (Nat.pos_of_ne_zero z)) using 1 <;>
      ring
  exact (mul_le_mul_of_nonneg_left low (Nat.cast_nonneg (α := ℝ) _)).trans (by exact_mod_cast u)

end
end MLWAS.Continuous.Cube

