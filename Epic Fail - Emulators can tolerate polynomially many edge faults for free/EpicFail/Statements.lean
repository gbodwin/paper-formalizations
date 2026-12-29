import EpicFail.RealPowers
import EpicFail.WalkReview
import EpicFail.StretchThree

noncomputable section
namespace EpicFail.Review
open EpicFail.Bounds
open scoped ENNReal
variable {V : Type} [DecidableEq V] {E H : Edges V} {w : Weight V} {t f h K k : ℕ}

def WalkEFT (E H : Edges V) (hs : ∀ x, s(x,x) ∉ E) (ht : ∀ x, s(x,x) ∉ H)
    (w : Weight V) (f t : ℕ) :=
  ∀ F : Edges V, F ⊆ E → F.card ≤ f →
    let G := simpleGraph (E \ F) (fun x he => hs x (Finset.mem_sdiff.mp he).1)
    ∃ w' : Weight V, (∀ x y, w' s(x,y) = distance G w x y) ∧
      ∀ x y, distance G w x y ≤ distance (simpleGraph H ht) w' x y ∧
        distance (simpleGraph H ht) w' x y ≤ t * distance G w x y

theorem walk_iff (hs : ∀ x, s(x,x) ∉ E) (ht : ∀ x, s(x,x) ∉ H) :
    WalkEFT E H hs ht w f t ↔ EFT E H w f t := by
  constructor
  · intro p F sub cap
    obtain ⟨w',eq,le⟩ := p F sub cap
    have same : w' = update (E \ F) w := by
      funext e
      induction e using Sym2.inductionOn with
      | _ x y => exact (eq x y).trans (weight_check _ _ _ _).symm
    subst w'
    intro x y
    simpa only [← metric_check] using le x y
  · intro p F sub cap
    refine ⟨update (E \ F) w,weight_check _ _,?_⟩
    intro x y
    simp only [← metric_check]
    exact p F sub cap x y

variable [Fintype V]

theorem one_four (E : Edges V) (hs : ∀ x, s(x,x) ∉ E) (w : Weight V) (f : ℕ)
    (odd : _root_.Odd k) :
    let n := (Fintype.card V : ℝ)
    ∃ H ⊆ E, ∃ ht : ∀ x, s(x,x) ∉ H,
      WalkEFT E H hs ht w f (2*k-1) ∧
      (H.card : ℝ) ≤ (↑(2*Odd.constant (k/2) : ℕ) : ℝ) *
        (n^(1+1/(k : ℝ)) + n^(1+1/((k : ℝ)+2))*(f : ℝ)^((k : ℝ)/(k+2)) +
          n^(1+1/((k : ℝ)+1))*(f : ℝ)^(1/2 : ℝ) + n*f) := by
  obtain ⟨h,rfl⟩ := odd
  obtain ⟨H,sub,eft,cap⟩ := Odd.odd_emulator E w hs f h
  rw [show (2*h+1)/2 = h by omega]
  exact ⟨H,sub,fun x hx => hs x (sub hx),(walk_iff _ _).mpr eft,odd_bound cap⟩

theorem one_five (E : Edges V) (hs : ∀ x, s(x,x) ∉ E) (w : Weight V)
    (odd : _root_.Odd k) (hk : 1 ≤ K)
    (small : (f : ℝ) ≤ K * (Fintype.card V : ℝ)^(2/((k : ℝ)*(k+1)))) :
    ∃ H ⊆ E, ∃ ht : ∀ x, s(x,x) ∉ H,
      WalkEFT E H hs ht w f (2*k-1) ∧
      (H.card : ℝ) ≤ (↑(2*Odd.constant (k/2)*K : ℕ) : ℝ) *
        (Fintype.card V : ℝ)^(1+1/(k : ℝ)) := by
  obtain ⟨h,rfl⟩ := odd
  have eq : (2/((↑(2*h+1 : ℕ) : ℝ)*(↑(2*h+1 : ℕ)+1))) *
      (↑((2*h+1)*(h+1) : ℕ) : ℝ) = (↑(1 : ℕ) : ℝ) := by
    push_cast
    rw [div_mul_eq_mul_div,div_eq_iff (by positivity)]
    ring
  have le := small_fault_range small eq
  rw [pow_one] at le
  obtain ⟨H,sub,eft,cap⟩ := Odd.corollary_one_five E w hs hk le
  rw [show (2*h+1)/2 = h by omega]
  exact ⟨H,sub,fun x hx => hs x (sub hx),(walk_iff _ _).mpr eft,real_base (by omega) cap⟩

theorem one_two (E : Edges V) (hs : ∀ x, s(x,x) ∉ E) (w : Weight V) (f : ℕ) :
    let n := (Fintype.card V : ℝ)
    ∃ H ⊆ E, ∃ ht : ∀ x, s(x,x) ∉ H, WalkEFT E H hs ht w f 5 ∧
      (H.card : ℝ) ≤ 96 * (n^(4/3 : ℝ) + n^(6/5 : ℝ)*(f : ℝ)^(3/5 : ℝ) + n*f) := by
  obtain ⟨H,sub,eft,h⟩ := Three.five_emulator E w hs f
  refine ⟨H,sub,fun x hx => hs x (sub hx),(walk_iff _ _).mpr eft,?_⟩
  let n := (Fintype.card V : ℝ)
  have ha : 0 ≤ n^(4/3 : ℝ) := by positivity
  have hb : 0 ≤ n^(6/5 : ℝ)*(f : ℝ)^(3/5 : ℝ) := by positivity
  have hc : 0 ≤ n*f := by unfold n; positivity
  rcases h with h|h|h
  · have le := real_base (by decide) h
    norm_num at le
    change (H.card : ℝ) ≤ 96*(n^(4/3 : ℝ)+n^(6/5 : ℝ)*(f : ℝ)^(3/5 : ℝ)+n*f)
    unfold n at *
    linarith only [le,hb,hc]
  · have le := real_term (a := 6/5) (b := 3/5) (by decide) (by norm_num) (by norm_num) h
    norm_num at le
    unfold n at *
    linarith only [le,ha,hc]
  · have le : (H.card : ℝ) ≤ 96*n*f := by unfold n; exact_mod_cast h
    unfold n at *
    linarith only [le,ha,hb]

theorem one_three (E : Edges V) (hs : ∀ x, s(x,x) ∉ E) (w : Weight V)
    (hk : 1 ≤ K) (small : (f : ℝ) ≤ K * (Fintype.card V : ℝ)^(2/9 : ℝ)) :
    ∃ H ⊆ E, ∃ ht : ∀ x, s(x,x) ∉ H, WalkEFT E H hs ht w f 5 ∧
      (H.card : ℝ) ≤ 96*K*(Fintype.card V : ℝ)^(4/3 : ℝ) := by
  have le := small_fault_range (i := 2) (k := 9) small (by norm_num)
  obtain ⟨H,sub,eft,cap⟩ := Three.corollary_one_three E w hs hk le
  have result := real_base (by decide) cap
  norm_num at result
  exact ⟨H,sub,fun x hx => hs x (sub hx),(walk_iff _ _).mpr eft,result⟩
end EpicFail.Review
