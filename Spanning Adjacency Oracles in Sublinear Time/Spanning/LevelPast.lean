import Spanning.LevelGrow

/-! Claim 6.1 in the actual prefix graph. At the start of round t+1,
records produced at the end of that round are still unavailable. -/
namespace Spanning.Levels
open Finset
variable {n : ℕ} {I : Input n} (p : Schedule I)

def earlier (t : ℕ) (v w : Vertex n) : Prop :=
  (∃ i < t, i < p.rounds ∧ joins p i v w) ∨
  (stop p v < t ∧ ∃ c, witness p v c = some w)

instance (t : ℕ) (v w : Vertex n) : Decidable (earlier p t v w) := by
  unfold earlier joins
  infer_instance

def recordedThrough (t : ℕ) :=
  I.graph.filter fun e => ∃ v w, e = key v w ∧ earlier p t v w

theorem recorded_end : recordedThrough p p.rounds = saved p := by
  ext e
  rw [recordedThrough,saved,mem_filter,mem_filter]
  apply and_congr_right
  intro _
  apply exists_congr
  intro v
  apply exists_congr
  intro w
  apply and_congr_right
  intro _
  rw [earlier,record,and_iff_right (stop_lt p v)]
  exact or_congr (exists_congr fun _ => by tauto) Iff.rfl

theorem link_by {i t : ℕ} {v w : Vertex n} (a : i < t) (b : i < p.rounds)
    (j : joins p i v w) : Link (recordedThrough p t) v w := by
  have g := saved_sub p (recorded_key p (.inl ⟨i,b,j⟩))
  have m : key v w ∈ recordedThrough p t :=
    mem_filter.mpr ⟨g,v,w,rfl,.inl ⟨i,a,b,j⟩⟩
  rcases le_total v w with le|le
  · exact .inl (by simpa [key,min_eq_left le,max_eq_right le] using m)
  · exact .inr (by simpa [key,min_eq_right le,max_eq_left le] using m)

theorem grew_by {i t : ℕ} {v c : Vertex n} (z : start p i v = some c) (before : i ≤ t) :
    Grew (recordedThrough p t) i (group (start p i) c) := by
  induction i generalizing v with
  | zero =>
    have h : group (start p 0) c = {c} := by ext; simp [mem_group,start]
    rw [h]
    exact .seed c
  | succ i ih =>
    have ch := (parent p z).1
    have lt : i < p.rounds := by
      simp only [chosen,Bool.and_eq_true,decide_eq_true_eq] at ch
      omega
    obtain ⟨w,e⟩ := previous p z
    refine .extend (ih e (by omega)) (group_grows p ch) ?_
    intro x hx old
    rcases (parent p (mem_group.mp hx)).2 with r|⟨y,r,j⟩
    · exact False.elim (old (mem_group.mpr r))
    · exact ⟨y,mem_group.mpr r,link_by p before lt j⟩

theorem diameter_at_start {t : ℕ} {x y c : Vertex n}
    (hx : start p t x = some c) (hy : start p t y = some c) :
    Short (induced (recordedThrough p t) (group (start p t) c)) x y (2*t) :=
  claim_6_1 (grew_by p hx le_rfl) (mem_group.mpr hx) (mem_group.mpr hy)

end Spanning.Levels
