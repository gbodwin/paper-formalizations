import SubsetFT.IntactUnion
import SubsetFT.DagSix
import SubsetFT.BranchFault
namespace SubsetFT.OnPath
open Scale Review Select Uniform Rect
variable {n : Nat} {s t x u v a b : Fin n} {G H : Rel n} {d : Bool}
variable {A : Type} [Zero A] [Add A] [LE A] [Scale A] {w : Cost n A}
variable {l S T : Hit.V n}

structure Shape (s t x : Fin n) : Prop where
  zero : s.val = 0
  long : 3 ≤ t.val
  skip : x.val = t.val+1
  last : x.val+1 = n

/-- Edges of the long branch 0,1,…,t and the shortcut 0,x,t. -/
def step (s t x a b : Fin n) :=
  (b.val = a.val+1 ∧ b.val ≤ t.val) ∨ a = s ∧ b = x ∨ a = x ∧ b = t

def graph (s t x : Fin n) (d : Bool) := close d (step s t x)

theorem mode (h : Shape s t x) (d : Bool) :
    Regime d (graph s t x d) (unit n) := by
  obtain ⟨z,lt,y,_⟩ := h
  constructor
  · rintro rfl
    apply Unlabelled.equivalence.mp
    refine ⟨fun _ => ⟨fun v => if v = x then 1 else 2*v.val,?_⟩,by simp⟩
    intro i j e
    simp [graph,close,step,Fin.ext_iff] at e
    dsimp only
    split <;> split <;> omega
  · rintro rfl
    refine ⟨?_,?_,fun _ _ => rfl⟩
    · intro i
      simp [graph,close,step,Fin.ext_iff]
      omega
    · rintro i j (e|⟨_,e⟩)
      · exact .inr ⟨rfl,e⟩
      · exact .inl e

theorem express (s t x : Fin n) (d : Bool) :
    Walk (graph s t x d) (unit n) s t 2 :=
  .step (.step (v := x) .nil (.inl (.inr (.inl ⟨rfl,rfl⟩))))
    (.inl (.inr (.inr ⟨rfl,rfl⟩)))

theorem bypass (h : Shape s t x) (d : Bool) :
    Walk (cut (graph s t x d) (.vertex x)) (unit n) s t t.val := by
  obtain ⟨z,_,far,_⟩ := h
  cases n with
  | zero => omega
  | succ m =>
    suffices ∀ i : Fin (m+1), i.val ≤ t.val →
        Walk (cut (graph s t x d) (.vertex x)) (unit (m+1)) s i i.val from this t (Nat.le_refl _)
    intro i
    induction i using Fin.induction with
    | zero => intro _;rw [show s = 0 from Fin.ext z];exact .nil
    | succ i ih =>
      intro le
      have low : i.castSucc.val < t.val := by simp at le ⊢;omega
      refine .step (ih (Nat.le_of_lt low)) ⟨.inl (.inl ⟨rfl,le⟩),?_⟩
      simp only [live,ne_eq,Fin.ext_iff]
      omega

theorem forwardOnly (h : Shape s t x) (e : graph s t x true t a) : False := by
  obtain ⟨z,_,far,_⟩ := h
  simp [graph,close,step,Fin.ext_iff] at e
  omega

theorem reverseMode (h : Shape s t x) (p : Pick (graph s t x d) w t s l) :
    d = false := by
  cases d with
  | false => rfl
  | true =>
    cases l with
    | nil =>
      have := p.choose_spec.1.1
      obtain ⟨_,_,_,_⟩ := h
      omega
    | cons i l => exact False.elim (forwardOnly h (tailPick p).1)

/-- All relevant queries have an intact optimal list of length ≤ 2. -/
theorem short (h : Shape s t x) (pr : projects (graph s t x d) (unit n) w)
    (ha : a = s ∨ a = t) (hb : b = s ∨ b = t)
    (p : Pick (graph s t x d) w a b l) :
    l.length ≤ 2 ∧ (a = b → l = []) := by
  have best := Suffix.optimalHops pr (fun _ _ e => e) p
  by_cases same : a = b
  · subst b
    have z := best.2 .nil
    exact ⟨by omega,fun _ => List.eq_nil_of_length_eq_zero (by omega)⟩
  refine ⟨best.2 ?_,fun e => False.elim (same e)⟩
  rcases ha with rfl|rfl <;> rcases hb with rfl|rfl
  · contradiction
  · exact express _ _ _ _
  · obtain rfl := reverseMode h p
    exact .step (.step (v := x) .nil (.inr ⟨rfl,.inr (.inr ⟨rfl,rfl⟩)⟩))
      (.inr ⟨rfl,.inr (.inl ⟨rfl,rfl⟩)⟩)
  · contradiction

theorem shortcut (h : Shape s t x) (pr : projects (graph s t x d) (unit n) w)
    (ha : a = s ∨ a = t) (hb : b = s ∨ b = t) (ne : a ≠ b)
    (p : Pick (graph s t x d) w a b l) : l = [x,b] := by
  have len := (short h pr ha hb p).1
  obtain ⟨z,lt,far,_⟩ := h
  cases l with
  | nil => exact False.elim (ne p.choose_spec.1.1)
  | cons y l =>
    obtain ⟨e,q⟩ := tailPick p
    simp only [graph,close,step,Fin.ext_iff] at e
    cases l with
    | nil =>
      have := q.choose_spec.1.1
      omega
    | cons j k =>
      simp only [List.length_cons] at len
      have empty : k = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst k
      obtain ⟨e',r⟩ := tailPick q
      have endJ : j = b := r.choose_spec.1.1
      simp only [graph,close,step,Fin.ext_iff] at e'
      have eq : y = x := Fin.ext (by omega)
      rw [eq,endJ]

end SubsetFT.OnPath
