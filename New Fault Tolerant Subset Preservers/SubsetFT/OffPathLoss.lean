import SubsetFT.LiteralBypass
namespace SubsetFT.OnPath
open Scale Review Select Uniform Rect
variable {n : Nat} {s t x u v a b : Fin n} {G H : Rel n} {d : Bool}
variable {A : Type} [Zero A] [Add A] [LE A] [Scale A] {w : Cost n A}
variable {l S T : Hit.V n}

/-- The intact optimum has two hops, while the stored optimum has
exactly t.val hops. -/
theorem costs (h : Shape s t x) (pos : Positive (graph s t x d) w)
    (pr : projects (graph s t x d) (unit n) w)
    (hs : S ⊆ [s,t]) (ht : T ⊆ [s,t]) (ms : s ∈ S) (mt : t ∈ T) :
    Best (graph s t x d) (unit n) s t 2 ∧
      Best (literal s t x d w S T) (unit n) s t t.val := by
  have ne : s ≠ t := by obtain ⟨_,_,_,_⟩ := h;omega
  obtain ⟨_,r⟩ := LeafCore.recost (w := w) (express s t x d)
  obtain ⟨k,p⟩ := existsPick pos r
  have opt := Suffix.optimalHops pr (fun _ _ e => e) p
  rw [shortcut h pr (.inl rfl) (.inr rfl) ne p] at opt
  rw [exactBypass h pos pr hs ht ms mt]
  refine ⟨opt,bypass h d,?_⟩
  have z := h.zero
  intro c q
  suffices ∀ {v k}, Walk (cut (graph s t x d) (.vertex x)) (unit n) s v k →
      v.val ≤ k from this q
  intro v k r
  induction r with
  | nil => omega
  | step _ e ih => have := chain e;simp only [unit];omega

theorem intactFails (h : Shape s t x) (pos : Positive (graph s t x d) w)
    (pr : projects (graph s t x d) (unit n) w)
    (hs : S ⊆ [s,t]) (ht : T ⊆ [s,t]) (ms : s ∈ S) (mt : t ∈ T) :
    ¬Preserves (graph s t x d) (literal s t x d w S T) (unit n) (productPairs S T)
      (single d true) := by
  intro good
  obtain ⟨c,q,le⟩ := (good.2 .ok trivial _ _ ⟨ms,mt⟩ 2).mp
    ⟨2,(express s t x d).mono (fun _ _ e => ⟨e,trivial⟩),Nat.le_refl _⟩
  have := (costs h pos pr hs ht ms mt).2.2 (q.mono (cutSub _ _))
  have := h.long
  omega

/-- Even if one tested *only* actual failures, vertex 1 is off the
original route. Its removal disconnects the printed graph alone. -/
theorem offPath (h : Shape s t x) (ha : a.val = 1) (pos : Positive (graph s t x d) w)
    (pr : projects (graph s t x d) (unit n) w)
    (hs : S ⊆ [s,t]) (ht : T ⊆ [s,t]) :
    Pick (graph s t x d) w s t [x,t] ∧ a ∉ [s,x,t] ∧
    Walk (cut (graph s t x d) (.vertex a)) (unit n) s t 2 ∧
    (∀ c, ¬Within (cut (literal s t x d w S T) (.vertex a)) (unit n) s t c) := by
  have z := h.zero
  have lt := h.long
  have far := h.skip
  obtain ⟨_,r⟩ := LeafCore.recost (w := w) (express s t x d)
  obtain ⟨k,p⟩ := existsPick pos r
  rw [shortcut h pr (.inl rfl) (.inr rfl) (by omega) p] at p
  refine ⟨p,by simp [Fin.ext_iff];omega,?_,?_⟩
  · have e : cut (graph s t x d) (.vertex a) s x :=
      ⟨.inl (.inr (.inl ⟨rfl,rfl⟩)),by simp [live,Fin.ext_iff];omega⟩
    exact .step (.step .nil e)
      ⟨.inl (.inr (.inr ⟨rfl,rfl⟩)),by simp [live,Fin.ext_iff];omega⟩
  rintro c ⟨b,q,_⟩
  have block : ∀ {v k}, Walk (cut (literal s t x d w S T) (.vertex a)) (unit n) s v k →
      v.val = 0 := by
    intro v k f
    induction f with
    | nil => exact z
    | @step i j b _ e ih =>
      have := chain (limited h pr hs ht e.1)
      have := e.2.2
      omega
  have := block q
  omega

end SubsetFT.OnPath
