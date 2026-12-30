import Permute
set_option autoImplicit false
namespace Bridge.Clean.Time.Nest
open Dye
variable {P V : Type} {s : Rows P V} {E : Edge P V} {A : P → P → Prop}
  {ps : List P} {vs : List V} {k b h : Nat} {q a t r : P} {x y : V}
  {l : List P}
theorem larger {f : P → Nat} {m : List P} (sub' : l.Sublist m) :
    total l f ≤ total m f := by
  induction sub' with
  | slnil => exact Nat.le_refl _
  | cons _ _ ih => rw [plus]; omega
  | cons_cons _ _ ih => rw [plus,plus]; omega

def pairs (l : List P) (f : P → P → Nat) :=
  total l (fun x => total l (f x))

theorem localCount (o : Strict A) (nd : l.Nodup) (sub' : l.Sublist ps)
    (g : P → P → P → Nat) (w : P → P → Nat)
    (pay : ∀ q ∈ l, ∀ a ∈ l, ∀ t ∈ l, A q a → A a t → 1 ≤ g q a t + w q t + w a t) :
    l.length*(l.length*l.length) ≤ 3*(l.length*l.length) +
      6*(triple ps g + 2*(l.length*pairs ps w)) := by
  have grow : triple l g ≤ triple ps g := by
    apply Nat.le_trans (larger sub')
    apply mon; intro _ _
    apply Nat.le_trans (larger sub')
    apply mon; intro _ _
    exact larger sub'
  have cost : pairs l w ≤ pairs ps w := by
    apply Nat.le_trans (larger sub')
    exact mon fun _ _ => larger sub'
  have a := countThree o l nd (fun q a t => g q a t + w q t + w a t) pay
  have e : triple l (fun q a t => g q a t + w q t + w a t) =
      triple l g + 2*(l.length*pairs l w) := by
    simp only [triple,pairs,Dye.add,Dye.const,scale,Nat.two_mul,Nat.add_assoc]
  rw [e] at a
  exact Nat.le_trans a (Nat.add_le_add_left (Nat.mul_le_mul_left _
    (Nat.add_le_add grow (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ cost)))) _)

variable (F : Levels s E A b h)

noncomputable def col (s : Rows P V) (ps : List P) (x : V) :=
  select ps (fun q => inc s q x)

noncomputable def G (ps : List P) (x : V) := triple ps (fun q a t => flag (good F x q a t))
noncomputable def B (ps : List P) (x : V) := pairs ps (fun q t => flag (bad F x q t))

theorem column (D : Data E s ps vs) (o : Strict A) (x : V) :
    let d := (col s ps x).length
    d*(d*d) ≤ 3*(d*d) + 6*(G F ps x + 2*(d*B F ps x)) := by
  apply localCount o (sub.nodup D.labels) sub (fun q a t => flag (good F x q a t))
    (fun q t => flag (bad F x q t))
  intro q m a n t p qa at'
  have qt := o.trans _ _ _ qa at'
  have hq : joint s q t x := ⟨(sel.mp m).2,(sel.mp p).2⟩
  have ha : joint s a t x := ⟨(sel.mp n).2,(sel.mp p).2⟩
  by_cases e : core F q t x
  · by_cases f : core F a t x
    · have u : good F x q a t := ⟨qa,at',⟨hq.1,ha.1⟩,hq,e,f⟩
      simp only [flag,ite_eq_left u]; omega
    have u : bad F x a t := ⟨at',ha,f⟩
    simp only [flag,ite_eq_left u]; omega
  have u : bad F x q t := ⟨qt,hq,e⟩
  simp only [flag,ite_eq_left u]; omega

theorem overallG (D : Data E s ps vs) (L : Law E A s k) (hk : 4 ≤ k) :
    total vs (G F ps) ≤ (ps.length*ps.length)*h := by
  unfold G triple
  rw [swap]
  rw [Nat.mul_assoc,← Dye.const,← Dye.const]
  apply mon; intro q _
  rw [swap]
  exact mon fun a _ => successCost F L D hk q a

theorem overallB (D : Data E s ps vs) (L : Law E A s k) :
    total vs (B F ps) ≤ (ps.length*ps.length)*(2*b) := by
  unfold B pairs
  rw [swap]
  rw [Nat.mul_assoc,← Dye.const,← Dye.const]
  apply mon; intro q _
  rw [swap]
  exact mon fun t _ => failCost F L D q t

theorem allCols (D : Data E s ps vs) :
    total vs (fun x => (col s ps x).length) = s.length := by
  apply Eq.trans _ (totalMass D.vertices D.col)
  apply Dye.eq; intro x _
  exact Trace.imageCount (l := select s (fun i => i.2=x)) (f := Prod.fst)
    (sub.nodup D.nd) D.labels
    (fun _ m _ n e => Prod.ext e ((sel.mp m).2.trans (sel.mp n).2.symm))
    (fun i m => ⟨D.row _ (sel.mp m).1,by
      change (i.1,x) ∈ s; rw [← (sel.mp m).2]; exact (sel.mp m).1⟩)
    (fun q m => ⟨(q,x),sel.mpr ⟨m,rfl⟩,rfl⟩)
end Bridge.Clean.Time.Nest
