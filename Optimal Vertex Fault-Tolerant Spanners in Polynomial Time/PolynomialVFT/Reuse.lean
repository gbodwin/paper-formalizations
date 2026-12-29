import PolynomialVFT.Rare
noncomputable section
namespace PolynomialVFT
open SimpleGraph Finset VFTSpanners
open scoped ENNReal
attribute [local instance] Classical.propDecidable
variable {V : Type} [DecidableEq V]

variable [Fintype V] {f b : ℕ} [NeZero f]
def amount (f b : ℕ) := (2*f)^2 * (2048*b)
abbrev Batch (V : Type) (f b : ℕ) := Fin (amount f b) → Draw V f

def both (e : Sym2 V) (r : Draw V f) := e.toFinset ⊆ sample r
def avoid (e : Sym2 V) (F : Finset V) (r : Draw V f) :=
  both e r ∧ Disjoint F (sample r)
def big (e : Sym2 V) (r : Draw V f) :=
  both e r ∧ 8192*Fintype.card V < f*(sample r).card

def success (e : Sym2 V) (F : Finset V) (x : Batch V f b) :=
  trials (both e) x ≤ 8192*b ∧ 256*b ≤ trials (avoid e F) x ∧ trials (big e) x ≤ 4*b

theorem clean_prob (e : Sym2 V) (he : ¬ e.IsDiag) (F : Finset V)
    (hF : F.card ≤ f) (hd : Disjoint F e.toFinset) :
    Fintype.card (Draw V f) ≤ 2*(2*f)^2*count (avoid (f := f) e F) := by
  rw [mul_assoc]
  unfold avoid both
  rw [conditional e he (fun S => Disjoint F S)]
  simp only [force,disjoint_union_right,hd,true_and]
  exact avoidance F hF

theorem both_prob (e : Sym2 V) (he : ¬ e.IsDiag) :
    (2*f)^2*count (both (f := f) e) = Fintype.card (Draw V f) := by
  have hh := conditional (f := f) e he (fun _ => True)
  simp only [and_true] at hh
  exact hh.trans (by simp [count])

theorem big_prob (hn : f ≤ Fintype.card V) (e : Sym2 V) (he : ¬ e.IsDiag) :
    2048*(2*f)^2*count (big (f := f) e) ≤ Fintype.card (Draw V f) := by
  rw [mul_assoc]
  unfold big both
  rw [conditional e he (fun S => 8192*Fintype.card V < f*S.card)]
  exact large_general 2048 hn e he

theorem reuse_upper {A : Type} [Fintype A] [Nonempty A] (P : A → Prop)
    (n d b a : ℕ) (hlen : a = n*d) (h : 2*n*count P ≤ Fintype.card A)
    (hb : b ≤ d) :
    2^b * count (fun x : Fin a → A => 2*d < trials P x) ≤ Fintype.card (Fin a → A) := by
  subst a
  exact le_trans (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) hb)
    (count_mono fun _ hh => Nat.le_of_lt hh)) (rare_upper P n d h)

theorem reuse_lower {A : Type} [Fintype A] [Nonempty A] (P : A → Prop)
    (D d b a : ℕ) (hlen : a = 4*D*d) (hd : 1 ≤ D) (h : Fintype.card A ≤ D*count P)
    (hb : b ≤ d) :
    2^b * count (fun x : Fin a → A => trials P x < d) ≤ Fintype.card (Fin a → A) := by
  subst a
  exact le_trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hb))
    (rare_lower P D d hd h)

theorem per_pair (e : Sym2 V) (he : ¬ e.IsDiag) (F : Finset V)
    (hF : F.card ≤ f) (hd : Disjoint F e.toFinset) (hn : f ≤ Fintype.card V) (b : ℕ) :
    2^b * count (fun x : Batch V f (b+2) => ¬success e F x) ≤
      Fintype.card (Batch V f (b+2)) := by
  let a := b+2
  let P := fun x : Batch V f a => 8192*a < trials (both e) x
  let Q := fun x : Batch V f a => trials (avoid e F) x < 256*a
  let R := fun x : Batch V f a => 4*a < trials (big e) x
  have h1 : 2^a * count P ≤ Fintype.card (Batch V f a) := by
    rw [show P = (fun x : Batch V f a => 2*(4096*a) < trials (both e) x) by
      unfold P; rw [show 8192*a = 2*(4096*a) by ring]]
    apply reuse_upper _ (2*f^2) _ _ _ (by unfold amount; ring) _ (by omega)
    rw [show 2*(2*f^2) = (2*f)^2 by ring]
    exact (both_prob e he).le
  have h2 : 2^a * count Q ≤ Fintype.card (Batch V f a) := by
    exact reuse_lower _ (2*(2*f)^2) _ _ _ (by unfold amount; ring) (by
      have hf := NeZero.pos f
      exact Nat.one_le_iff_ne_zero.mpr (by positivity)) (clean_prob e he F hF hd) (by omega)
  have h3 : 2^a * count R ≤ Fintype.card (Batch V f a) := by
    rw [show R = (fun x : Batch V f a => 2*(2*a) < trials (big e) x) by
      unfold R; rw [show 4*a = 2*(2*a) by ring]]
    apply reuse_upper _ (1024*(2*f)^2) _ _ _ (by unfold amount; ring) _ (by omega)
    rw [show 2*(1024*(2*f)^2) = 2048*(2*f)^2 by ring]
    exact big_prob hn e he
  have h4 : count (fun x : Batch V f a => ¬ success e F x) ≤ count P + (count Q + count R) := by
    refine le_trans (count_mono ?_) ((count_or P (fun x => Q x ∨ R x)).trans
      (Nat.add_le_add_left (count_or Q R) _))
    intro x hx
    simp only [P,Q,R,success] at *
    omega
  have heq : 2^a = 2^b*4 := by rw [show a = b+2 from rfl,pow_add]; rfl
  rw [heq] at h1 h2 h3
  change 2^b * count (fun x : Batch V f a => ¬success e F x) ≤ Fintype.card (Batch V f a)
  nlinarith only [h1,h2,h3,Nat.mul_le_mul_left (2^b) h4,Nat.zero_le (Fintype.card (Batch V f a))]
end PolynomialVFT
