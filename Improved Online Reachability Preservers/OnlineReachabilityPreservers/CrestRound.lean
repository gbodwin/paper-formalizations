import OnlineReachabilityPreservers.CrestCut

/-! A round keeps a position only if it can be either endpoint of
a return, even after local exclusions. The other endpoint and all
intermediate comparisons must use positions present in this round. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Crest
open Finset Comparison
open scoped Classical
variable {n p W k h : ℕ} {K L : Type} [Fintype L] [Fintype K] {src : Family n p}
  {S : Finset (Cell n p)} {key : L → Cell n p → K}

noncomputable def allow (key : L → Cell n p → K) (S : Finset (Cell n p))
    (v : Cell n p) (D : L → Finset K) :=
  S.filter fun u => ∀ l, key l u = key l v ∨ key l u ∉ D l

def Side (src : Family n p) (W k : ℕ) (S : Finset (Cell n p)) (v : Cell n p) (b : Bool) :=
  if b then ∃ y, Back src W k S v.1 v.2 y else ∃ x, Back src W k S v.1 x v.2

def Ready (src : Family n p) (W k h : ℕ) (key : L → Cell n p → K)
    (S : Finset (Cell n p)) (v : Cell n p) :=
  ∀ D : L → Finset K, (∀ l, (D l).card ≤ h) →
    ∀ b, Side src W k (allow key S v D) v b

noncomputable def next (src : Family n p) (W k h : ℕ) (key : L → Cell n p → K)
    (S : Finset (Cell n p)) :=
  S.filter (Ready src W k h key S)

theorem batch (ss : ∀ i, (src i).Nodup) (ph : 0 < h)
    (R : Finset (Cell n p)) (sub : R ⊆ S) (b : Bool)
    (bad : Cell n p → L → Finset K) (few : ∀ v ∈ R, ∀ l, (bad v l).card ≤ h)
    (blocked : ∀ v ∈ R, ¬ Side src W k (allow key S v (bad v)) v b) :
    ∃ T ⊆ R, R.card ≤ (4*h)^Fintype.card L*T.card ∧ ∀ i x y, ¬ Back src W k T i x y := by
  obtain ⟨T,part,low,good⟩ := pick_many R ph key bad few univ
  have span (v) (on : v ∈ T) : T ⊆ allow key S v (bad v) :=
    fun u hit => mem_filter.mpr ⟨sub (part hit),fun l => good v on u hit l (mem_univ l)⟩
  rw [card_univ] at low
  refine ⟨T,part,low,?_⟩
  intro i x y ret
  have l : (i,x) ∈ T := fiber_mem.mp (of_decide_eq_true (List.mem_filter.mp ret.1.1).2)
  have r : (i,y) ∈ T := fiber_mem.mp (of_decide_eq_true (List.mem_filter.mp ret.1.2.1).2)
  cases b with
  | true => exact blocked _ (part l) (by simp only [Side,↓reduceIte]; exact ⟨y,ret.mono ss (span _ l)⟩)
  | false => exact blocked _ (part r) (by simp only [Side,Bool.false_eq_true,↓reduceIte]; exact ⟨x,ret.mono ss (span _ r)⟩)

theorem round (ss : ∀ i, (src i).Nodup) (ph : 0 < h) (key : L → Cell n p → K)
    (W k : ℕ) (S : Finset (Cell n p)) :
    ∃ T ⊆ S, (S \ next src W k h key S).card ≤ (2*(4*h)^Fintype.card L)*T.card ∧
      ∀ i x y, ¬ Back src W k T i x y := by
  let A := S \ next src W k h key S
  have mask (v : Cell n p) : ∃ D : L → Finset K, ∃ b : Bool,
      (∀ l, (D l).card ≤ h) ∧ (v ∈ A → ¬ Side src W k (allow key S v D) v b) := by
    by_cases on : v ∈ A
    · obtain ⟨m,out⟩ := mem_sdiff.mp on
      have no : ¬ Ready src W k h key S v := fun yes => out (mem_filter.mpr ⟨m,yes⟩)
      unfold Ready at no
      push Not at no
      obtain ⟨D,small,b,fail⟩ := no
      exact ⟨D,b,small,fun _ => fail⟩
    exact ⟨fun _ => ∅,false,by simp,fun a => (on a).elim⟩
  choose D b small fail using mask
  have heavy : ∃ a, A.card ≤ 2*(A.filter fun v => b v = a).card := by
    have eq := card_filter_add_card_filter_not (s := A) (fun v => b v = true)
    simp only [Bool.not_eq_true] at eq
    rcases le_total (A.filter fun v => b v = true).card (A.filter fun v => b v = false).card with l|l
    · exact ⟨false,by omega⟩
    exact ⟨true,by omega⟩
  obtain ⟨a,large⟩ := heavy
  let R := A.filter fun v => b v = a
  have inside : R ⊆ S := (filter_subset _ _).trans sdiff_subset
  obtain ⟨T,sub,pay,safe⟩ := batch (W := W) (k := k) (key := key) ss ph R inside a D
    (fun v _ => small v) (by
      intro v hv
      obtain ⟨m,e⟩ := mem_filter.mp hv
      rw [← e]
      exact fail v m)
  exact ⟨T,sub.trans inside,large.trans ((Nat.mul_le_mul_left 2 pay).trans_eq (mul_assoc ..).symm),safe⟩

end OnlineReachabilityPreservers.Crest
