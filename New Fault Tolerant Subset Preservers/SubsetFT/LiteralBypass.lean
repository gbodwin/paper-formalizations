import SubsetFT.BypassGraph
namespace SubsetFT.OnPath
open Scale Review Select Uniform Rect
variable {n : Nat} {s t x u v a b : Fin n} {G H : Rel n} {d : Bool}
variable {A : Type} [Zero A] [Add A] [LE A] [Scale A] {w : Cost n A}
variable {l S T : Hit.V n}

/-- Even before selecting a failure, account for both endpoint orders,
the diagonal and failed endpoints. An actual contributed arc must come
from failure of x. -/
theorem fromShortcut (h : Shape s t x) (pr : projects (graph s t x d) (unit n) w)
    (hs : S ⊆ [s,t]) (ht : T ⊆ [s,t])
    (e : printed (graph s t x d) w S T u v) : cut (graph s t x d) (.vertex x) u v := by
  obtain ⟨a,b,y,k,m,g,f,p,mem,q,r⟩ := e
  have ha : a = s ∨ a = t := by simpa using hs g
  have hb : b = s ∨ b = t := by simpa using ht f
  have nz : m ≠ [] := by
    rintro rfl
    obtain ⟨l,j,eq⟩ := r
    have := congrArg List.length eq
    simp at this;omega
  have ya : y ≠ a := by
    cases m with
    | nil => contradiction
    | cons i m => exact Ne.symm (tailPick q).1.2.1
  have yb := Suffix.liveEnd q nz
  have ne : a ≠ b := by
    intro eq
    rw [(short h pr ha hb p).2 eq] at mem
    exact ya (List.mem_singleton.mp mem)
  rw [shortcut h pr ha hb ne p] at mem
  have yx : y = x := by simpa [ya,yb] using mem
  subst y
  exact arcIn q.choose_spec.1 r

abbrev literal (s t x : Fin n) (d : Bool) (w : Cost n A) (S T : Hit.V n) :=
  close d (printed (graph s t x d) w S T)

theorem limited (h : Shape s t x) (pr : projects (graph s t x d) (unit n) w)
    (hs : S ⊆ [s,t]) (ht : T ⊆ [s,t]) :
    Sub (literal s t x d w S T) (cut (graph s t x d) (.vertex x)) := by
  rintro i j (e|⟨hd,e⟩)
  · exact fromShortcut h pr hs ht e
  obtain ⟨f,g⟩ := fromShortcut h pr hs ht e
  exact ⟨((mode h d).2 hd).2.1 f,g.2,g.1⟩

/-- The literal construction does supply a genuine long replacement. -/
theorem supplied (h : Shape s t x) (pos : Positive (graph s t x d) w)
    (pr : projects (graph s t x d) (unit n) w) (ms : s ∈ S) (mt : t ∈ T) :
    ∃ c, Walk (literal s t x d w S T) (unit n) s t c := by
  have ne : s ≠ t := by obtain ⟨_,_,_,_⟩ := h;omega
  obtain ⟨_,z⟩ := LeafCore.recost (w := w) (express s t x d)
  obtain ⟨k,p⟩ := existsPick pos z
  have mem : x ∈ s::k := by rw [shortcut h pr (.inl rfl) (.inr rfl) ne p];simp
  obtain ⟨_,r⟩ := LeafCore.recost (w := w) (bypass h d)
  obtain ⟨l,a,q,b⟩ := existsPick (G := cut (graph s t x d) (.vertex x)) (w := w)
    (fun _ _ e => pos e.1) r
  obtain ⟨_,f,_⟩ := pr (cutSub _ _) q b
  refine ⟨_,list_to_walk (routeOn f ?_)⟩
  exact fun _ _ e => .inl ⟨s,t,x,k,l,ms,mt,p,mem,⟨a,q,b⟩,e⟩

theorem chain (e : cut (graph s t x d) (.vertex x) u v) :
    (v.val = u.val+1 ∧ v.val ≤ t.val) ∨ (d = false ∧ u.val = v.val+1 ∧ u.val ≤ t.val) := by
  simp only [cut,graph,close,step,live] at e
  grind

/-- A walk through the chain must traverse every forward edge. -/
theorem crossEach (h : Shape s t x)
    (sub : Sub H (cut (graph s t x d) (.vertex x))) {c}
    (q : Walk H (unit n) s t c) (step : v.val = u.val+1) (lim : v.val ≤ t.val) : H u v := by
  obtain ⟨z,_,_,_⟩ := h
  suffices ∀ {b k}, Walk H (unit n) s b k → u.val < b.val → H u v from this q (by omega)
  intro b k r
  induction r with
  | nil => omega
  | @step i j c _ e ih =>
    intro gt
    by_cases before : u.val < i.val
    · exact ih before
    have := chain (sub e)
    have a : i = u := Fin.ext (by omega)
    have b : j = v := Fin.ext (by omega)
    exact a ▸ b ▸ e

theorem exactBypass (h : Shape s t x) (pos : Positive (graph s t x d) w)
    (pr : projects (graph s t x d) (unit n) w)
    (hs : S ⊆ [s,t]) (ht : T ⊆ [s,t]) (ms : s ∈ S) (mt : t ∈ T) :
    literal s t x d w S T = cut (graph s t x d) (.vertex x) := by
  have sub := limited h pr hs ht
  obtain ⟨_,q⟩ := supplied h pos pr ms mt
  funext i j
  apply propext
  refine ⟨fun e => sub e,fun e => ?_⟩
  rcases chain e with k|⟨eq,a,b⟩
  · exact crossEach h sub q k.1 k.2
  rcases crossEach h sub q a b with f|⟨_,f⟩
  · exact .inr ⟨eq,f⟩
  · exact .inl f

end SubsetFT.OnPath
