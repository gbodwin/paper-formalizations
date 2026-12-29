import Directed.TieGuarantee
namespace Directed.LDD
open Finset Maker Height

def line (i j : Fin 4) := i.val+1 = j.val
instance : DecidableRel line := fun i j => inferInstanceAs (Decidable (i.val+1 = j.val))

theorem fixed (L : ℚ) (lo : 1 < L) (hi : L ≤ 2) :
    initial line L = initial line 2 := by
  have pos : 0 < L := by linarith
  ext j
  simp only [initial,mem_filter,Program.metric_far (u:=fun _ => 1/L) (fun _ => by positivity),
    Program.metric_far (u:=fun _ => (1:ℚ)/2) (fun _ => by norm_num),Far]
  have e (T : Finset (Fin 4)) : 1 ≤ ∑ _i ∈ T, (1:ℚ)/L ↔ 1 ≤ ∑ _i ∈ T, (1:ℚ)/2 := by
    simp only [sum_const,nsmul_eq_mul,one_div,← div_eq_mul_inv,one_le_div pos,
      one_le_div (by norm_num : (0:ℚ)<2)]
    constructor
    · intro h
      have k : 1 < T.card := by exact_mod_cast lo.trans_le h
      exact_mod_cast k
    exact fun h => hi.trans h
  simp only [e]

def q := (initial line 2).card

theorem count : 1 ≤ q ∧ q ≤ 16 := by
  have forward {a b : Fin 4} {S} (h : Can line S a b) : a.val ≤ b.val := by
    induction h with
    | refl => exact le_rfl
    | edge e => unfold line at e; omega
    | step e _ _ ih => unfold line at e; omega
  have e : ((3,0) : Adaptive.Pair (Fin 4)) ∈ initial line 2 := by
    apply mem_filter.mpr
    refine ⟨mem_univ _, (Program.metric_far (u:=fun _ => (1:ℚ)/2) (fun _ => by norm_num)).mpr ?_⟩
    intro S h
    have f : (3:ℕ) ≤ 0 := forward h
    omega
  exact ⟨card_pos.mpr ⟨_,e⟩,(card_le_univ _).trans (by simp [Adaptive.Pair])⟩

def len (k : ℕ) : ℚ := (↑(4*q:ℕ):ℚ) / ((↑(2*q:ℕ):ℚ)+((↑(2^k:ℕ)):ℚ)⁻¹)
def mass (k : ℕ) :=
  weight (initial line (len k)) univ (fun _ _ => 1/len k)

theorem parameters (k : ℕ) :
    1 < len k ∧ len k ≤ 2 ∧ Small (k+12) (len k) ∧
    mass k = (↑(2*q:ℕ):ℚ)+((↑(2^k:ℕ)):ℚ)⁻¹ := by
  let z : ℚ := ↑(2^k:ℕ)
  have pos : 0 < z := by unfold z; positivity
  have a : z⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by unfold z; exact_mod_cast (one_le_pow₀ (by decide : (1:ℕ) ≤ 2) (n:=k)))
  have v : (1:ℚ) ≤ q := by exact_mod_cast count.1
  have l : 1 < len k := by
    unfold len
    change 1 < (↑(4*q:ℕ):ℚ) / ((↑(2*q:ℕ):ℚ)+z⁻¹)
    rw [one_lt_div (by positivity)]
    push_cast
    linarith
  have u : len k ≤ 2 := by
    unfold len
    change (↑(4*q:ℕ):ℚ) / ((↑(2*q:ℕ):ℚ)+z⁻¹) ≤ 2
    rw [div_le_iff₀ (by positivity)]
    push_cast
    linarith [inv_pos.mpr pos]
  have i : Small k z := by
    unfold Small z
    simp
    exact one_le_pow₀ (by decide)
  have s : Small 6 (↑(4*q:ℕ):ℚ) := by
    unfold Small
    have := count.2
    simp only [Rat.num_natCast,Rat.den_natCast,Int.natAbs_natCast]
    omega
  have t : Small 5 (↑(2*q:ℕ):ℚ) := by
    unfold Small
    have := count.2
    simp only [Rat.num_natCast,Rat.den_natCast,Int.natAbs_natCast]
    omega
  refine ⟨l,u,(s.div (t.add i.inv)).mono (by omega),?_⟩
  rw [mass,weight,fixed _ l u,sum_const,sum_const,card_univ,Fintype.card_fin]
  change q • (4 • (1/len k)) = _
  have qpos : (0:ℚ) < q := by linarith
  simp only [nsmul_eq_mul,len]
  push_cast
  field_simp
end Directed.LDD
