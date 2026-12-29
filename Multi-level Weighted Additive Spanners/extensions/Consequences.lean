import ExactSkip
import Claims
import Trial
namespace MLWAS.Amended
open Finset
open scoped Classical
noncomputable section
variable {V : Type} [Fintype V] {G : Graph V} {H F K : Edges V} {x y : V}
  {P : Finset (V × V)} {R : Finset V}

theorem substitute (sub : H ⊆ G.E) (hit : SampleHit G H R x y) (tr : Output G R K) :
    Covers G (H ∪ K) (6*G.W) x y := by
  have sp := (all_runs tr).1
  have sk := union_subset sub sp.1
  have ss : Spans G (H ∪ K) (2*G.W) R :=
    ⟨sk,fun a ha b hb => (sp.2 a ha b hb).mono subset_union_right⟩

  · intro d w
    rcases hit d w with ⟨j,r,hj⟩|⟨a,ha,b,hb,u,v,i,j,k,p,q,r,h,ax,by'⟩
    · exact ⟨_,r.mono subset_union_left,by omega⟩
    obtain ⟨l,t,hl⟩ := detour subset_union_left ss ha hb ax by' q
    exact ⟨_,((p.mono subset_union_left).append t).append (r.mono subset_union_left),by omega⟩

inductive Stages (G : Graph V) : Finset (V × V) → Edges V → Prop
  | done : Stages G ∅ ∅
  | next {P Q : Finset (V × V)} {H F K : Edges V} {R : Finset V} :
    P.Nonempty → Stage G 64 P Q H R → Output G R K → Stages G Q F →
    Stages G P (H ∪ K ∪ F)

theorem stages_exist (G : Graph V) (P : Finset (V × V)) : ∃ F, Stages G P F := by
  induction P using Finset.strongInductionOn with
  | _ P ih =>
    rcases P.eq_empty_or_nonempty with e|ne
    · subst P; exact ⟨_,.done⟩
    obtain ⟨Q,H,R,s⟩ := Continuous.Original.preparation G P ne
    obtain ⟨K,tr⟩ := output_exists G R
    have lt : Q.card < P.card := by
      have := s.shrink
      have := card_pos.mpr ne
      omega
    obtain ⟨F,t⟩ := ih Q ⟨s.remaining,fun h => lt.not_ge (card_le_card h)⟩
    exact ⟨_,.next ne s tr t⟩

theorem stages_spec (hw : 1 ≤ G.W) (r : Stages G P F) :
    F ⊆ G.E ∧ (∀ e ∈ P, Covers G F (6*G.W) e.1 e.2) ∧
    (F.card:ℝ) ≤ 1664*Fintype.card V*G.W*root4 P.card := by
  induction r with
  | done => simp [root4]
  | @next P Q H F K R _ stage out _ ih =>
    obtain ⟨sp,_,sz⟩ := all_runs out
    refine ⟨union_subset (union_subset stage.sub sp.1) ih.1,?_,?_⟩
    · intro e he
      by_cases q : e ∈ Q
      · exact (ih.2.1 e q).mono subset_union_right
      exact (substitute stage.sub (stage.hit e he q) out).mono subset_union_left
    · have n : (H ∪ K ∪ F).card ≤ H.card + (K).card + F.card :=
        (card_union_le ..).trans (Nat.add_le_add_right (card_union_le ..) _)
      apply (Nat.cast_le.mpr n).trans
      rw [Nat.cast_add,Nat.cast_add]
      have w : (1:ℝ) ≤ G.W := by exact_mod_cast hw
      have a := mul_le_mul_of_nonneg_left w
        (show 0 ≤ 64*Fintype.card V*root4 P.card by unfold root4; positivity)
      have b := mul_le_mul_of_nonneg_left stage.sample
        (show 0 ≤ 12*(Fintype.card V:ℝ)*G.W by positivity)
      have c := mul_le_mul_of_nonneg_left (half_root stage.shrink)
        (show 0 ≤ (832:ℝ)*Fintype.card V*G.W by positivity)
      linarith [stage.cost,ih.2.2]

theorem corollary_two (G : Graph V) (P : Finset (V × V)) :
    ∃ F, (if 0 < G.W then Stages G P F else F = ∅) ∧ F ⊆ G.E ∧
      (∀ e ∈ P, Covers G F (6*G.W) e.1 e.2) ∧
      (F.card:ℝ) ≤ 1664*Fintype.card V*G.W*root4 P.card := by
  by_cases hw : 0 < G.W
  · obtain ⟨F,t⟩ := stages_exist G P
    exact ⟨F,by rw [ite_eq_left hw]; exact t,stages_spec hw t⟩
  have z : G.E = ∅ := eq_empty_iff_forall_notMem.mpr fun e he => by
    obtain ⟨l,u⟩ := G.bounds e he
    omega
  refine ⟨G.E,by rw [ite_eq_right hw]; exact z,Subset.rfl,
    fun _ _ _ w => ⟨_,w,Nat.le_add_right ..⟩,?_⟩
  simp only [z,card_empty,Nat.cast_zero,root4]
  positivity

variable {T : ℕ → Finset V} {L : ℕ} {α : ℝ}

theorem corollary_seven (unit : G.W = 1) (nested : Antitone T)
    (ha : 0 < α) (hu : α < 1) (shrink : Decay L T α) :
    ∃ f, (∀ i < L, Output G (T i) (f i)) ∧
    Feasible (network G 2 T nested) L (each L f) ∧
    (cost L (each L f):ℝ) ≤
      12 * Fintype.card V * Real.sqrt (T 0).card / (1-Real.sqrt α)^2 := by
  choose f a using fun i => output_exists G (T i)
  refine ⟨f,fun i _ => a i,?_⟩
  simp only [Real.sqrt_eq_rpow]
  apply theorem_six ha hu (by norm_num) shrink (by positivity)
  · intro i _
    have h := (all_runs (a i)).1
    rw [unit,mul_one] at h
    exact h
  intro i _
  simpa only [unit,Nat.cast_one,mul_one,Real.sqrt_eq_rpow] using (all_runs (a i)).2.2
end
end MLWAS.Amended
