import VFTEmulators.FanValid
namespace VFTEmulators.Gadget
open Finset N FilterFan
open scoped Classical ENNReal
noncomputable section
variable {m p : ℕ} (J : Net m) (R : Finset (Coin (N m p)))

open Role
def roots (m p : ℕ) : Role → Finset (N m p)
 | U => {u} | V => {v} | Hub => {w} | Z => {z} | P => {r} | T => {t}
 | X => univ.image x | A => univ.image a | Y => univ.image y | I => ∅
def grow (b : Role) (i : N m p) (c : Role) :=
  if digit b c = 6 then near J i else roots m p c
theorem atRoot {i j : N m p} (e : okEdge J i j) : i ∈ roots m p (role i) := by
  cases i <;> simp [roots,role]
  cases j <;> exact lt_irrefl 0 e.1
theorem atNext {i j : N m p} (e : okEdge J i j) : j ∈ grow J (role i) i (role j) := by
  unfold grow
  split_ifs with g
  · rw [readDigit J _ _ e] at g
    cases i <;> cases j <;> simp [tag] at g
    · rename_i i j
      exact mem_image.mpr ⟨(i,j),mem_filter.mpr ⟨g,rfl⟩,rfl⟩
    rename_i j i
    exact mem_image.mpr ⟨(i,j),mem_filter.mpr ⟨g,rfl⟩,rfl⟩
  exact atRoot J (j := i) (by unfold okEdge;rw [flip];exact e)

theorem rootBound {s : ℕ} (eq : m = s^40) (c : Role) :
    (roots m p c).card ≤ s^origin c := by
  cases c <;> simp [roots,origin,wide] <;> exact card_image_le.trans (by simp [eq])
theorem growBound {s : ℕ} (eq : m = s^40) (cap : Cap J (s^5)) (b : Role) (i : N m p) (c : Role) :
    (grow J b i c).card ≤ s^step b c := by
  unfold grow step;split_ifs
  · cases i <;> simp [near]
    · exact card_image_le.trans (cap.1 _)
    exact card_image_le.trans (cap.2 _)
  exact rootBound eq _

def chart (p : ℕ) (l : Coin Role) : Finset (Coin (N m p)) :=
  (roots m p l.1).biUnion fun b =>
    (grow J l.1 b l.2.2.1).biUnion fun d =>
      match l.2.2.2 with
      | none => (grow J l.2.2.1 d l.2.1).image fun c => (b,c,d,none)
      | some k => (grow J l.2.2.1 d k).biUnion fun e =>
          (grow J k e l.2.1).image fun c => (b,c,d,some e)
theorem covered {q : Coin (N m p)} (h : q ∈ potential J p) : q ∈ chart J p (shape q) := by
  obtain ⟨b,c,d,_|e⟩ := q
  · obtain ⟨l,k⟩ := (potential2 J ..).mp h
    exact mem_biUnion.mpr ⟨b,atRoot J l,mem_biUnion.mpr ⟨d,atNext J l,
      mem_image.mpr ⟨c,atNext J k,rfl⟩⟩⟩
  obtain ⟨l,k,g⟩ := (potential3 J ..).mp h
  exact mem_biUnion.mpr ⟨b,atRoot J l,mem_biUnion.mpr ⟨d,atNext J l,
    mem_biUnion.mpr ⟨e,atNext J k,mem_image.mpr ⟨c,atNext J g,rfl⟩⟩⟩⟩
theorem distribute {D E : Type} [DecidableEq E] {A : Finset D} {B : D → Finset E}
    {a b : ℕ} (ha : A.card ≤ a) (hb : ∀ i, (B i).card ≤ b) :
    (A.biUnion B).card ≤ a*b := by
  apply card_biUnion_le.trans
  exact (sum_le_sum (s := A) (fun i _ => hb i)).trans (by simpa using Nat.mul_le_mul_right b ha)
theorem chartBound {s : ℕ} (eq : m = s^40) (cap : Cap J (s^5)) (l : Coin Role) :
    (chart J p l).card * s^tax l ≤ s^expo l := by
  obtain ⟨b,c,d,_|e⟩ := l <;>
    simp only [chart,expo,pow_add, mul_assoc (s^origin b)]
  all_goals
    simp only [← mul_assoc]
    apply Nat.mul_le_mul_right
    simp only [mul_assoc]
    apply distribute (rootBound eq _)
    intro i
    apply distribute (growBound J eq cap ..)
    intro j
  · exact card_image_le.trans (growBound J eq cap ..)
  apply distribute (growBound J eq cap ..)
  exact fun _ => card_image_le.trans (growBound J eq cap ..)

end
end VFTEmulators.Gadget
