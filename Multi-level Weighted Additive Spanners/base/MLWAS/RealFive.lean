import MLWAS.RealSearch
namespace MLWAS.Continuous
open Finset
noncomputable section
open scoped Classical
variable {V : Type} {G : Graph V} {H F K : Edges V} {x y z : V}
  {S : Finset V} {d t i j : ℝ} {a b k c N : ℕ} {D : Trip G}
open Repair (hits bits imageOf avoids smallSets small_count small_mem pow_bits avoid_card
  hits_le in_avoid repeat_bound union_bound hubBits sample_size sample_sub Weights)


variable [Fintype V] {p : Param V}

def overhead (G : Graph V) := levels G * (8*codeBits G + 8*hubBits V)

def base (G : Graph V) := Nat.sqrt (Fintype.card V / width G) + 1

def tune (G : Graph V) : Param V :=
  ⟨base G,Nat.succ_pos _, base G * width G,by
    have w : 0 < width G := Nat.succ_pos _
    have h : Fintype.card V / width G < base G * base G := Nat.lt_succ_sqrt _
    rw [← mul_assoc]
    exact ((Nat.div_lt_iff_lt_mul w).mp h).le⟩

theorem result_spec (balance : p.B * width G = p.U) (r : Result G p S H) :
    Spans G H (2*G.W) S ∧ ∀ K, Spans G K (2*G.W) S →
      H.card ≤ overhead G * p.U * K.card := by
  rcases r with ⟨a,rfl⟩|⟨a,g,_,loss,t,_,w,_,u,rfl,valid⟩
  · exact ⟨trivial_level a,by simp⟩
  refine ⟨valid,?_⟩
  intro K ok
  have gc : g ≤ K.card := by
    by_contra! h
    have l := loss K.card (nontrivial_cost a ok) h
    exact (loss_bound (nontrivial_cost a (input_ok G S)) l ok).false
  apply (finish_size ..).trans
  apply le_trans (Nat.add_le_add (sample_size (pick G w) u) le_rfl)
  unfold reps overhead
  have act := active_lower ok
  calc
    _ ≤ 2*(levels G*(4*K.card))*(codeBits G*(p.B*width G)) +
      levels G*(4*p.U*hubBits V*(2*K.card)) := by gcongr
    _ = _ := by rw [balance]; ring

theorem tuned (G : Graph V) (q : width G ≤ Fintype.card V) :
    ((tune G).U:ℝ) ≤ 2 * Real.sqrt ((Fintype.card V:ℝ)*width G) := by
  let n := Fintype.card V
  let w := width G
  let b := Nat.sqrt (n/w)
  have h : b*b*w ≤ n := (Nat.mul_le_mul_right w (Nat.sqrt_le _)).trans (Nat.div_mul_le_self ..)
  have t : ((b*w:ℕ):ℝ) ≤ Real.sqrt ((n:ℝ)*w) := by
    rw [Real.le_sqrt (by positivity) (by positivity)]
    exact_mod_cast (show (b*w)^2 ≤ n*w from (by
      convert Nat.mul_le_mul_right w h using 1; ring))
  have u : (w:ℝ) ≤ Real.sqrt ((n:ℝ)*w) := by
    rw [Real.le_sqrt (by positivity) (by positivity),sq]
    exact_mod_cast Nat.mul_le_mul_right w q
  change ((↑((b+1)*w)):ℝ) ≤ 2*Real.sqrt ((n:ℝ)*w)
  rw [Nat.succ_mul,Nat.cast_add]
  exact (add_le_add t u).trans_eq (two_mul _).symm

variable {T : ℕ → Finset V} {L : ℕ} {R f : ℕ → Edges V}

theorem real_bound (nested : Antitone T)
    (out : ∀ i < L, Result G (tune G) (T i) (f i))
    (ok : Feasible (network G T nested) L R) :
    Feasible (network G T nested) L (rounding L f) ∧
    cost L (rounding L f) ≤ 4 * overhead G * (tune G).U * cost L R := by
  obtain ⟨a,b⟩ := approx_round
    (P := network G T nested) (L := L) (q := (overhead G:ℝ)*(tune G).U) (by positivity)
    (f := f) (fun i hi => (result_spec rfl (out i hi)).1)
    (fun i hi H h => by exact_mod_cast (result_spec rfl (out i hi)).2 H h) ok
  rw [← mul_assoc] at b
  exact ⟨a,by exact_mod_cast b⟩

theorem real_five (G : Graph V) (nested : Antitone T) (L : ℕ) :
    ∃ f, (∀ i < L, Result G (tune G) (T i) (f i)) ∧
      Feasible (network G T nested) L (rounding L f) ∧
      ∀ R, Feasible (network G T nested) L R →
        cost L (rounding L f) ≤ 4*overhead G*(tune G).U*cost L R := by
  let f := fun i => (result_exists G (tune G) (T i)).choose
  have out : ∀ i < L, Result G (tune G) (T i) (f i) :=
    fun i _ => (result_exists G (tune G) (T i)).choose_spec
  exact ⟨f,out,round_valid (fun i hi => (result_spec rfl (out i hi)).1),
    fun _ ok => (real_bound nested out ok).2⟩

theorem depend (nested : Antitone T)
    (out : ∀ i < L, Result G (tune G) (T i) (f i))
    (ok : Feasible (network G T nested) L R)
    (q : width G ≤ Fintype.card V) (a : ℝ)
    (aa : 0 ≤ a) (small : (width G:ℝ)*(T 0).card ≤ a^2*Fintype.card V) :
    (cost L (rounding L f):ℝ)*Real.sqrt (T 0).card ≤
      8 * overhead G * a * Fintype.card V * cost L R := by
  have u : Real.sqrt ((Fintype.card V:ℝ)*width G)*Real.sqrt (T 0).card ≤ a*Fintype.card V := by
    rw [← Real.sqrt_mul (by positivity),Real.sqrt_le_iff]
    refine ⟨by positivity,?_⟩
    convert mul_le_mul_of_nonneg_left small (Nat.cast_nonneg (α := ℝ) (Fintype.card V)) using 1 <;> ring
  have bound : (cost L (rounding L f):ℝ) ≤ 4*overhead G*(tune G).U*cost L R := by
    exact_mod_cast (real_bound nested out ok).2
  apply (mul_le_mul_of_nonneg_right bound (Real.sqrt_nonneg _)).trans
  have h := (mul_le_mul_of_nonneg_right (tuned G q) (Real.sqrt_nonneg (T 0).card))
  rw [mul_assoc] at h
  have j := h.trans (mul_le_mul_of_nonneg_left u (by norm_num))
  convert mul_le_mul_of_nonneg_left j (show 0 ≤ 4*(overhead G:ℝ)*cost L R by positivity) using 1 <;> ring

end
end MLWAS.Continuous

