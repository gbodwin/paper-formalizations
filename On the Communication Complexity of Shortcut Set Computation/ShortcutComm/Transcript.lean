import ShortcutComm.Protocol
import ShortcutComm.Prediction

/-! Transcript rectangles, including a final bit containing Bob's
decision. Prefixes are padded with zero bits only at terminal leaves. -/

namespace ShortcutComm.Info
open Protocol
noncomputable section
variable {A B R : Type} {I : Type} {q : ℕ}

def trace : (k : ℕ) → Protocol A B R → A → B → Label k
  | 0, _, _, _ => Fin.elim0
  | _+1, .done _, _, _ => fun _ => false
  | k+1, .alice f p, a, b => Fin.cons (f a) (trace k (p (f a)) a b)
  | k+1, .bob f p, a, b => Fin.cons (f b) (trace k (p (f b)) a b)

theorem head_tail {u v : Bool} {x y : Label q}
    (h : (Fin.cons u x : Label (q+1)) = Fin.cons v y) : u = v ∧ x = y := by
  exact ⟨by simpa using congrFun h 0,funext fun i => by simpa using congrFun h i.succ⟩

theorem crossed {a u : A} {b v : B} {p : Protocol A B R} (hc : p.cost a b ≤ q)
    (he : trace q p a b = trace q p u v) :
    trace q p a v = trace q p u v ∧ p.out a v = p.out u v := by
  induction q generalizing p with
  | zero =>
    cases p with
    | done => exact ⟨rfl,rfl⟩
    | alice | bob => simp [cost] at hc
  | succ q ih =>
    cases p with
    | done => exact ⟨rfl,rfl⟩
    | alice f p =>
      simp only [trace] at he ⊢
      obtain ⟨heq,ht⟩ := head_tail he
      simp only [cost] at hc
      rw [← heq] at ht
      obtain ⟨h1,h2⟩ := ih (p := p (f a)) (by omega) ht
      simp only [out,← heq,h1,h2,and_self]
    | bob f p =>
      simp only [trace] at he ⊢
      obtain ⟨heq,ht⟩ := head_tail he
      simp only [cost] at hc
      rw [← heq] at ht
      obtain ⟨h1,h2⟩ := ih (p := p (f b)) (by omega) ht
      simp only [out,← heq,h1,h2,and_self]

def Rect (f : A → B → R) : Prop := ∀ a b u v, f a b = f u v → f a v = f u v

def label (q : ℕ) (p : Protocol A B (B → Bool)) (a : A) (b : B) : Label (q+1) :=
  Fin.cons ((p.out a b) b) (trace q p a b)

theorem label_rect (p : Protocol A B (B → Bool)) (hc : ∀ a b, p.cost a b ≤ q) :
    Rect (label q p) := by
  intro a b u v he
  obtain ⟨_,ht⟩ := head_tail he
  obtain ⟨h1,h2⟩ := crossed (hc a b) ht
  rw [label,label,h1,h2]

theorem zero_cost (p : Protocol A B R) (a u : A) (b : B) (hc : p.cost a b = 0) :
    p.out a b = p.out u b := by
  cases p with
  | done => rfl
  | alice | bob => simp [cost] at hc

end
end ShortcutComm.Info
