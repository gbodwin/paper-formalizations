import Weak.Graph
import Weak.Search
namespace Directed.LDD
open Finset Maker Fair Adaptive
variable {E : Type} [Fintype E] [LinearOrder E] {A : Finset E → Prop}
    [Fintype (Subtype A)] {b : E → ℚ}
attribute [local instance] sortCuts

def sampler (p : Subtype A → ℚ) : Code (Finset E) :=
  let l := arrange (active p)
  match l with
  | [] => .emit ∅
  | i::_ => (build p i l).2.bind (fun X => .emit X.val)

theorem sample_spec {p : Subtype A → ℚ} (h : Mix A b (Subtype A) Subtype.val p)
    (s : (active p).card ≤ Fintype.card E+2) :
    ∃ q, Weak A (fun e => (b e:ℝ)) q ∧ Matches (sampler p) q (Fintype.card E + 2) := by
  classical
  have total : ∑ i, (p i:ℝ) = 1 := by rw [← cast_sum,h.total,Rat.cast_one]
  let q : Law (Finset E) :=
    ⟨Subtype A,fun i => p i,Subtype.val,fun i => Rat.cast_nonneg.mpr (h.nn i),total⟩
  refine ⟨q,⟨h.cuts,fun e => ?_⟩,?_⟩
  · have t := Rat.cast_le (K:=ℝ) |>.mpr (h.cap e)
    simpa [q,Law.prob,Law.mean,cast_sum,apply_ite Rat.cast,mul_ite] using t
  obtain ⟨n,e,d⟩ := arrangement (active p)
  have z (f : Subtype A → ℝ) :
      ((arrange (active p)).map (fun i => (p i:ℝ)*f i)).sum = ∑ i, (p i:ℝ)*f i := by
    rw [← List.sum_toFinset _ n,e]
    apply sum_subset (subset_univ _)
    intro i _ hi
    have u : p i = 0 := by simpa [active] using hi
    simp [u]
  have ne : arrange (active p) ≠ [] := by
    intro k
    have u := z (fun _ => 1)
    simp [k,total] at u
  let i := (arrange (active p)).head ne
  have k : sampler p = (build p i (arrange (active p))).2.bind (fun X => .emit X.val) := by
    unfold sampler i
    generalize arrange (active p) = l at *
    cases l with
    | nil => contradiction
    | cons => rfl
  obtain ⟨_,ok,le,t⟩ := build_spec p i h.nn (arrange (active p))
  rw [k]
  refine ⟨Code.bind_ok _ _ ok (fun _ => trivial),
    (Code.bind_depth _ (fun X : Subtype A => .emit X.val) (d:=0) (fun _ => le_rfl)).trans (by simpa only [Nat.add_zero] using le.trans (d.le.trans s)),?_⟩
  intro f
  have full := t (fun _ => 1)
  rw [z] at full
  have one : ((build p i (arrange (active p))).1:ℝ) = 1 := by
    have c (u : Code (Subtype A)) : u.val (fun _ => 1) = 1 := by
      induction u with
      | emit => rfl
      | fork _ _ _ l r => simp only [Code.val,l,r]; ring
    simpa [c,total] using full
  rw [Code.bind_val]
  have v := t (fun j => f j.val)
  rw [one,one_mul,z] at v
  exact v

def drawCut (h : Bound A b) (hb : ∀ e, 0 ≤ b e) := sampler (distribution h hb)

theorem draw_spec (h : Bound A b) (hb : ∀ e, 0 ≤ b e) :
    let c := drawCut h hb
    (∀ t X, Code.read t c = .emit X → A X) ∧ Work c (Fintype.card E+2) ∧
    ∃ q, Weak A (fun e => (b e:ℝ)) q ∧ Exact q c := by
  obtain ⟨a,s,_⟩ := distribution_spec h hb
  obtain ⟨q,w,m⟩ := sample_spec a s
  exact ⟨m.sound A w.1,m.work,q,w,m.exact⟩
end Directed.LDD
