import Unlayered.Costly
namespace Unlayered.Product.Config
open SimpleGraph Moves Grid Finset
open scoped Classical
noncomputable section
variable (C : Config) (a : C.Demand) {u v : C.Node} {L : C.Record}

def StripeMove (u v : C.Node) (L : C.Record) (same : Bool) :=
  ∃ (b : C.Demand) (i : ℕ), i < len C.ho b ∧ (C.Same a b ↔ same = true) ∧
    v = C.port b (i+1) ∧ ∃ A B, L = A++B ∧ C.Internal u (C.stop b i) A ∧
    B.toFinset = C.chain b i ∧ B.length = C.m+1

def Quiet (u v : C.Node) (L : C.Record) :=
  C.Internal u v L ∨ C.StripeMove a u v L true

def Costly (u v : C.Node) (L : C.Record) :=
  C.Backward u v L ∨ C.Zigzag u v L ∨ C.StripeMove a u v L false

theorem split (h : C.Kind u v L) : C.Quiet a u v L ∨ C.Costly a u v L := by
  rcases h with h|⟨w,A,B,rfl,ha,b,i,hi,rfl,rfl,hb,hl⟩|h|h
  · exact .inl (.inl h)
  · by_cases hs : C.Same a b
    · exact .inl (.inr ⟨b,i,hi,by simp [hs],rfl,A,B,rfl,ha,hb,hl⟩)
    · exact .inr (.inr (.inr ⟨b,i,hi,by simp [hs],rfl,A,B,rfl,ha,hb,hl⟩))
  · exact .inr (.inl h)
  · exact .inr (.inr (.inl h))

/-- The Boolean records whether the decomposition contains a backward,
zigzag or different-stripe move. -/
inductive Pieces : {u v : C.Node} → C.product.Walk u v → Bool → Prop
  | stop {u : C.Node} (hu : C.Mark u) : Pieces (.nil : C.product.Walk u u) false
  | quiet {u v w : C.Node} {p : C.product.Walk u v} {q : C.product.Walk v w} {b : Bool}
      (h : IsMove C.Mark p) (hp : C.Quiet a u v p.edges) (hq : Pieces q b) :
      Pieces (p.append q) b
  | costly {u v w : C.Node} {p : C.product.Walk u v} {q : C.product.Walk v w} {b : Bool}
      (h : IsMove C.Mark p) (hp : C.Costly a u v p.edges) (hq : Pieces q b) :
      Pieces (p.append q) true

theorem pieces {p : C.product.Walk u v} {r} (h : C.Decomposed p r) :
    ∃ b, C.Pieces a p b := by
  induction h with
  | stop hu => exact ⟨false,.stop hu⟩
  | step h hk _ ih =>
    obtain ⟨b,hb⟩ := ih
    rcases C.split a hk with hl|hr
    · exact ⟨b,.quiet h hl hb⟩
    · exact ⟨true,.costly h hr hb⟩

theorem off_route (hm : 0 < C.m) {e : Sym2 C.Node} {b : C.Demand} {i : ℕ}
    (he : e ∈ L) (h : e ∈ C.chain b i) (hn : e ∉ C.route a) : ¬ C.Covered a L := by
  intro hh
  obtain ⟨k,hk⟩ := C.interior hm h
  exact C.off_core ((hh e he).resolve_right hn _ hk)
end
end Unlayered.Product.Config
