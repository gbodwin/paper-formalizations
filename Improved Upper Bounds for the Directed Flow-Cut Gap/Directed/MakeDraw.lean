import Directed.MakeUpdate
namespace Directed.Maker
open Finset Adaptive Fair Witness
variable {V : Type} [Fintype V] [LinearOrder V] {G : V → V → Prop} [DecidableRel G]
    {P : Finset (Pair V)} {U : Finset V} {B : ℚ} {w : Family V}

def draw (G : V → V → Prop) [DecidableRel G] (U : Finset V) (w : Family V)
    (P : Finset (Pair V)) (live : P.Nonempty) (q : ↥P → Finset V → Code (Finset V)) :=
  (demand P live).bind fun j =>
    let f := Program.metric G (w j.val) j.val.1
    (sampler (w j.val) f).bind (fun t => q j (hit U (w j.val) f t))

theorem faithful (v : OK G P U (real w) B) (live : P.Nonempty)
    (q : ↥P → Finset V → Code (Finset V)) {d : ℕ}
    (ok : ∀ j y, (q j y).ok) (dep : ∀ j y, (q j y).depth ≤ d) :
    let c := draw G U w P live q
    c.ok ∧ c.depth ≤ Fair.budget (Fintype.card V) + d ∧
    ∃ t : Trial P (real w) (dist G (real w)), (∀ j, ContinuousLevel (t.cuts j)) ∧
      ∀ F, P.card*c.val F = ∑ j : ↥P, (t.cuts j).law.mean (fun x =>
        (q j (hit U (real w j.val) (dist G (real w) j.val) x)).val F) := by
  let f (j : ↥P) := Program.metric G (w j.val) j.val.1
  have e (j : ↥P) : dist G (real w) j.val = lift (f j) := by
    funext x; exact metric_cast (v.nn j) G _ _
  have h (j : ↥P) := Program.metric_label (v.nn j) (v.far j)
  have lab (j : ↥P) : Label G (lift (w j.val)) (lift (f j)) j.val.1 j.val.2 := by
    rw [← e]; exact h j
  choose l cl _ _ using fun j : ↥P => Fair.level (u:=lift (w j.val))
    (v.nn j) (lab j) (fun x => ⟨_,rfl⟩) (fun x => ⟨_,rfl⟩)
  have s (j : ↥P) := sampler_spec U (lab j).hi (l j) (cl j)
  have t (j : ↥P) : ∃ c : Levels (real w j.val) (dist G (real w) j.val), ContinuousLevel c ∧
      ∀ F : Finset V → ℝ, (sampler (w j.val) (f j)).val (fun x => F (hit U (w j.val) (f j) x)) =
      c.law.mean (fun x => F (hit U (real w j.val) (dist G (real w) j.val) x)) := by
    rw [e]; exact ⟨l j,cl j,(s j).2.2⟩
  choose c ct eq using t
  obtain ⟨a,b,u⟩ := demand_spec live
  let r (j : ↥P) := (sampler (w j.val) (f j)).bind (fun x => q j (hit U (w j.val) (f j) x))
  refine ⟨(demand P live).bind_ok r a (fun j =>
    Code.bind_ok _ _ (s j).1 (fun _ => ok _ _)),?_,⟨live,c⟩,ct,?_⟩
  · apply ((demand P live).bind_depth r (d:=2*Fintype.card V+d) ?_).trans
    · have he := card_bound P
      unfold Fair.budget; omega
    intro j
    exact (Code.bind_depth _ _ (d:=d) (fun _ => dep j _)).trans (Nat.add_le_add_right (s j).2.1 _)
  · intro F
    change (P.card:ℝ)*((demand P live).bind r).val F = _
    rw [Code.bind_val,u]
    apply sum_congr rfl
    intro j _
    unfold r
    rw [Code.bind_val]
    exact eq j (fun y => (q j y).val F)
end Directed.Maker
