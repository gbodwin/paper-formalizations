import ReachabilityPreservers.Envelope
namespace ReachabilityPreservers.MDGC
open Finset FM
open scoped Classical
abbrev Addr := List Bool
abbrev Rates := Addr → ℚ

def descend (x : Rates) (b : Bool) := fun p => x (p ++ [b])

def combineRates (c : ℚ) (l r : Rates) (p : Addr) :=
  match p.reverse with
  | [] => c
  | false::t => l t.reverse
  | true::t => r t.reverse

@[simp] theorem descendL (c : ℚ) (l r : Rates) : descend (combineRates c l r) false = l := by
  funext p; simp [descend,combineRates]
@[simp] theorem descendR (c : ℚ) (l r : Rates) : descend (combineRates c l r) true = r := by
  funext p; simp [descend,combineRates]
@[simp] theorem combineNil (c : ℚ) (l r : Rates) : combineRates c l r [] = c := rfl

variable {V : Type*} [LinearOrder V] {t u : Tree V} {Q : Graph V} {p : Expr Addr}

def fill (x : Rates) (a : Addr) : Tree V → Tree V
  | .nil => .nil
  | .leaf g => .leaf g
  | .gate E _ t => .gate E (x a) (fill x (false::a) t)
  | .fork l r => .fork (fill x (false::a) l) (fill x (true::a) r)

def encode : Tree V → Rates
  | .nil | .leaf _ => fun _ => 0
  | .gate _ q t => combineRates q (encode t) (fun _ => 0)
  | .fork l r => combineRates 0 (encode l) (encode r)

omit [LinearOrder V] in
theorem decode (t : Tree V) (x : Rates) (a : Addr) (h : ∀ b, x (b++a) = encode t b) :
    fill x a (shape t) = t := by
  induction t generalizing a with
  | nil | leaf => rfl
  | gate E q t i =>
    have e : x a = q := h []
    rw [shape,fill,e,i]
    intro b
    simpa [encode,combineRates] using h (b++[false])
  | fork l r i j =>
    rw [shape,fill,i,j]
    · intro b;simpa [encode,combineRates] using h (b++[true])
    intro b;simpa [encode,combineRates] using h (b++[false])

omit [LinearOrder V] in
theorem realized (e : shape u = t) : ∃ x, fill x [] t = u := by
  rw [← e]
  exact ⟨encode u,decode _ _ _ (fun _ => by simp)⟩

omit [LinearOrder V] in
theorem fill_shape (t : Tree V) (x : Rates) (a : Addr) : shape (fill x a t) = shape t := by
  induction t generalizing a <;> simp only [shape,fill, *]

omit [LinearOrder V] in
theorem bill_aff (t : Tree V) (a : Addr) : Aff (fun x => bill (fill x a t)) := by
  induction t generalizing a with
  | nil | leaf => exact const _
  | gate E q t i =>
    simp only [fill,bill,mul_comm _ (E.card:ℚ)]
    exact ((coord a).times _).plus (i _)
  | fork l r i j => exact (i _).plus (j _)

omit [LinearOrder V] in
theorem bill_nn {b : ℚ} (h : nested b t) : 0 ≤ bill t := by
  induction t generalizing b with
  | nil | leaf => exact le_rfl
  | gate E q t i => exact add_nonneg (mul_nonneg h.1 (Nat.cast_nonneg _)) (i h.2.2)
  | fork l r i j => exact add_nonneg (i h.1) (j h.2)

omit [LinearOrder V] in
theorem domain (t : Tree V) (a : Addr) (h : Aff p) :
    ∃ s, (∀ f ∈ s, Aff f) ∧ ∀ x, Sat s x ↔ nested (p x) (fill x a t) := by
  induction t generalizing a p with
  | nil | leaf => exact ⟨∅,by simp,by simp [Sat,fill,nested]⟩
  | gate E q t i =>
    obtain ⟨s,e,w⟩ := i (false::a) (coord a)
    refine ⟨insert (fun x => x a) (insert (fun x => p x - x a) s),?_,?_⟩
    · simp only [mem_insert]
      rintro f (rfl|rfl|m)
      · exact coord _
      · exact h.sub (coord a)
      exact e _ m
    intro x
    rw [fill,nested,← w x]
    simp only [Sat,forall_mem_insert,sub_nonneg]
  | fork l r i j =>
    obtain ⟨s,e,w⟩ := i (false::a) h
    obtain ⟨u,f,y⟩ := j (true::a) h
    refine ⟨s ∪ u,fun g m => (mem_union.mp m).elim (e g) (f g),fun x => ?_⟩
    rw [fill,nested,← w,← y]
    simp only [Sat,mem_union,or_imp,forall_and]

end ReachabilityPreservers.MDGC
