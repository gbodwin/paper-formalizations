import PortProduct
set_option autoImplicit false
open Hierarchy Hierarchy.Hop Hierarchy.Hop.Weighted Modular21
open scoped Classical
noncomputable section
namespace Ports
variable {l : ℕ} (F : Alphabet l) [NeZero F.modulus] {P W : Type}
  [Inhabited W] {K : ℕ} (π : Letter F ≃ P) (B : Box W P K)
open Layout

def terminal (b : Bool) (s : Start F) : (layout F π).Vert W :=
  (layout F π).put (endRow (2*l) b,s) default

omit [NeZero F.modulus] [Inhabited W] in
theorem border (b : Bool) (s : Start F) :
    ¬(layout F π).inner (endRow (2*l) b,s) := by
  change ¬(0 < (endRow (2*l) b).val ∧ (endRow (2*l) b).val < 2*l)
  cases b <;> simp [endRow]

def span (l K : ℕ) := (2*l-1)^K
theorem spanPos (hl : 2 ≤ l) (K : ℕ) : 0 < span l K := Nat.pow_pos (by omega)

def nextBox (hl : 2 ≤ l) : Box ((layout F π).Vert W) (Start F) (K+1) where
  graph := (layout F π).graph B (spanPos hl K)
  cells := ((layout F π).substitution B (spanPos hl K)).build
  D := (2*l)*span l K + (2*l-1)*B.D
  bound := (layout F π).boundLevel B (span l K)
  port := terminal F π
  ends b a := by
    let L := layout F π
    change L.level B (span l K) (L.put (endRow (2*l) b,a) default) = _
    unfold Layout.level
    have n : ¬L.inner (L.idx (L.put (endRow (2*l) b,a) (default : W))) := border F π b a
    rw [ite_eq_right n]
    change (endRow (2*l) b).val * span l K + ((endRow (2*l) b).val-1)*B.D + 0 = _
    cases b <;> simp [endRow]
  separate b c a e h := by
    have g : (endRow (2*l) b,a) = (endRow (2*l) c,e) := congrArg (layout F π).idx h
    exact ⟨endsDistinct (by omega) (Prod.mk.inj g).1,(Prod.mk.inj g).2⟩
  single b a d g z h := by
    have eq : d=K := Nat.succ.inj g
    subst d
    apply (layout F π).outside _ (border F π b a)
    exact inj (((layout F π).substitution B (spanPos hl K)).eqK.mp h)

def distance (l K : ℕ) := (2*K-1)*l*(2*l-1)^(K-1)

theorem recursive (l K : ℕ) (hk : 0<K) :
    (2*l)*span l K+(2*l-1)*distance l K = distance l (K+1) := by
  have h : 2*(K+1)-1=2+(2*K-1) := by omega
  unfold distance span
  rw [Nat.add_sub_cancel,h,show (2*l-1)*((2*K-1)*l*(2*l-1)^(K-1))=
    (2*K-1)*l*(2*l-1)^K by
      rw [mul_left_comm,← pow_succ',Nat.sub_add_cancel hk]]
  ring

/-- Iterated construction. Each level uses its own common permutation
between the actual modular alphabet and the preceding set of ports. -/
inductive Built (l : ℕ) : {K : ℕ} → {V P : Type} → Box V P K → Prop
  | base (F : Alphabet l) [NeZero F.modulus] (hl : 2 ≤ l) : Built l (firstBox F hl)
  | next {k : ℕ} {V P : Type} [Inhabited V] (F : Alphabet l) [NeZero F.modulus]
      (π : Letter F ≃ P) (B : Box V P k) (hl : 2 ≤ l) :
      Built l B → Built l (nextBox F π B hl)

omit [Inhabited W] in
theorem Built.length (h : Built l B) : 0<K ∧ B.D = distance l K := by
  induction h with
  | base => simp [firstBox,distance]
  | next _ _ _ _ _ ih =>
    refine ⟨by omega,?_⟩
    simp only [nextBox,ih.2]
    exact recursive _ _ ih.1

omit [Inhabited W] in
theorem convert {H : Finset (W × W)} {β : ℕ} {ε : ℝ} (r : B.graph.Hopset H β ε) :
    ∃ D : Finset (W × W), D.card ≤ 2*H.card ∧
    (∀ e ∈ D, B.cells.IsLong e.1 e.2) ∧ B.graph.Hopset D ((2*K+1)*β) ε :=
  B.cells.lemma43 r
end Ports
end
