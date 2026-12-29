import LastLevel
namespace MLWAS.Correction
open Finset
open scoped Classical
noncomputable section
variable {V : Type} {G : Graph V} {T : ℕ → Finset V} {L i : ℕ}
  {f R : ℕ → Edges V} {A : ℝ}

def AtLevel (G : Graph V) (S : Finset V) (H : Edges V) (A : ℝ) :=
  Spans G H (2*G.W) S ∧ ∀ K, Spans G K (2*G.W) S →
    (H.card:ℝ) * Real.sqrt S.card ≤ A * K.card

def Correct (G : Graph V) (h : Antitone T) (L : ℕ) (f : ℕ → Edges V) (A : ℝ) :=
  Feasible (network G (2*G.W) T h) L (install T L f) ∧
  (∀ i < L, (T i).card ≤ 1 → install T L f i = ∅) ∧
  ((∀ i < L, (T i).card ≤ 1) → cost L (install T L f) = 0) ∧
  ∀ R, Feasible (network G (2*G.W) T h) L R →
    (cost L (install T L f):ℝ) ≤ 4*(A/Real.sqrt (minimum T L))*cost L R

theorem uniform_price (h : Antitone T) (hi : i < height T L)
    (a : AtLevel G (T i) (f i) A) (K) (ok : Spans G K (2*G.W) (T i)) :
    ((f i).card:ℝ) ≤ A/Real.sqrt (minimum T L)*K.card := by
  obtain ⟨p,_,b⟩ := last h ((Nat.zero_le i).trans_lt hi)
  obtain ⟨l,s⟩ := (kept h).mp hi
  have sq := Real.sqrt_le_sqrt (Nat.cast_le (α:=ℝ) |>.mpr (b i l s))
  have pos : 0 < minimum T L := by omega
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ (by positivity : 0 < Real.sqrt (minimum T L))).mpr
  exact (mul_le_mul_of_nonneg_left sq (by positivity)).trans (a.2 K ok)

theorem round_five (h : Antitone T) (p : 0 ≤ A)
    (jobs : ∀ i < height T L, AtLevel G (T i) (f i) A) : Correct G h L f A := by
  let P := network G (2*G.W) T h
  have ok : ∀ i < height T L, Valid P i (f i) := fun i hi => (jobs i hi).1
  obtain ⟨feas,e⟩ := restore h (round_valid ok)
  refine ⟨feas,fun i hi s => zero_tail h hi s,fun z => (empty (f:=f) h z).2.2.2,?_⟩
  intro R r
  have le := before T L
  have short : Feasible P (height T L) R :=
    ⟨fun i hi => r.1 i (hi.trans_le le),fun i j ij hj => r.2 i j ij (hj.trans_le le)⟩
  have q : 0 ≤ A / Real.sqrt (minimum T L) := by positivity
  have a := approx_round q ok (fun i hi => uniform_price h hi (jobs i hi)) short
  have cmp : cost (height T L) R ≤ cost L R :=
    sum_le_sum_of_subset_of_nonneg (range_mono le) fun _ _ _ => Nat.zero_le _
  rw [e]
  exact a.2.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr cmp) (by positivity))

theorem raise {S : Finset V} {H : Edges V} {B : ℝ}
    (w : AtLevel G S H A) (l : A ≤ B) : AtLevel G S H B :=
  ⟨w.1,fun K ok => (w.2 K ok).trans (mul_le_mul_of_nonneg_right l (Nat.cast_nonneg _))⟩

end
end MLWAS.Correction
