import LightEFTSpanners.CorrectedProjectedProgress

/-! Minimize the principal objective, then minimize each coordinate
subject to all earlier attained values. This reduction works with
arbitrary choices of minimizer, including in the extended variables. -/
namespace LightEFTSpanners.CoordinateMin
open HalfSupport
variable {A : Type*}

abbrev Point (A : Type*) := A → ℚ
abbrev Objective (A : Type*) := Point A → ℚ
abbrev Fixes (A : Type*) := List (A × ℚ)

def Meets (p : Point A → Prop) (c : Objective A) (v : ℚ) (l : Fixes A) (x : Point A) :=
  p x ∧ c x = v ∧ ∀ z ∈ l, x z.1 = z.2

def MinAt (p : Point A → Prop) (c : Objective A) (x : Point A) :=
  p x ∧ ∀ y, p y → c x ≤ c y

abbrev Next (A : Type*) := ℚ → Fixes A → A → Point A

def Correct (p : Point A → Prop) (c : Objective A) (step : Next A) :=
  ∀ v l i, (∃ x, Meets p c v l x) → MinAt (Meets p c v l) (fun x => x i) (step v l i)

def Face (p q : Point A → Prop) :=
  ∀ x y z, q x → p y → p z → (∀ i, y i + z i = 2*x i) → q y ∧ q z

def Affine (c : Objective A) :=
  ∀ x y z, (∀ i, y i + z i = 2*x i) → c y + c z = 2*c x

variable {p : Point A → Prop} {c : Objective A} {v : ℚ} {l : Fixes A} {x : Point A}
  {step : Next A}

theorem initial_face (hc : Affine c) (hx : MinAt p c x) :
    Face p (Meets p c (c x) []) := by
  intro a b d ha hb hd h
  have he := hc _ _ _ h
  have hv := ha.2.1
  have hb' := hx.2 b hb
  have hd' := hx.2 d hd
  exact ⟨⟨hb,by linarith,by simp⟩,⟨hd,by linarith,by simp⟩⟩

theorem add_fix {i : A} {t : ℚ} :
    Meets p c v ((i,t)::l) x ↔ Meets p c v l x ∧ x i = t := by
  simp only [Meets,List.forall_mem_cons]
  tauto

theorem refine_face {i : A} (hf : Face p (Meets p c v l))
    (hx : MinAt (Meets p c v l) (fun y => y i) x) :
    Face p (Meets p c v ((i,x i)::l)) := by
  intro a b d ha hb hd h
  obtain ⟨ha',he⟩ := add_fix.mp ha
  obtain ⟨hb',hd'⟩ := hf a b d ha' hb hd h
  have hm : x i ≤ b i := hx.2 b hb'
  have hn : x i ≤ d i := hx.2 d hd'
  exact ⟨add_fix.mpr ⟨hb',by linarith [h i]⟩,add_fix.mpr ⟨hd',by linarith [h i]⟩⟩

structure State (A : Type*) where
  point : Point A
  pins : Fixes A
  calls : ℕ

def advance (step : Next A) (v : ℚ) (s : State A) (i : A) : State A :=
  let y := step v s.pins i
  ⟨y,(i,y i)::s.pins,s.calls+1⟩

def run (c : Objective A) (x : Point A) (step : Next A) (order : List A) :=
  order.foldl (advance step (c x)) (⟨x,[],1⟩ : State A)

def Good (p : Point A → Prop) (c : Objective A) (v : ℚ) (s : State A) :=
  Meets p c v s.pins s.point ∧ Face p (Meets p c v s.pins)

theorem advance_good (hs : Correct p c step) {s : State A}
    (h : Good p c v s) (i : A) : Good p c v (advance step v s i) := by
  have ht := hs v s.pins i ⟨s.point,h.1⟩
  exact ⟨add_fix.mpr ⟨ht.1,rfl⟩,refine_face h.2 ht⟩

theorem fold_spec (hs : Correct p c step) {s : State A}
    (h : Good p c v s) (order : List A) :
    let z := order.foldl (advance step v) s
    Good p c v z ∧ z.calls = s.calls + order.length ∧
    ∀ i, (i ∈ order ∨ ∃ t, (i,t) ∈ s.pins) → ∃ t, (i,t) ∈ z.pins := by
  induction order generalizing s with
  | nil => exact ⟨h,rfl,by simp⟩
  | cons i l ih =>
    obtain ⟨hg,hc,hp⟩ := ih (advance_good hs h i)
    refine ⟨hg,?_,?_⟩
    · rw [List.foldl_cons,hc,List.length_cons]
      simp only [advance]
      omega
    · intro j hj
      apply hp j
      rcases hj with hj | ⟨t,ht⟩
      · rcases List.mem_cons.mp hj with rfl | hj
        · exact Or.inr ⟨_,List.mem_cons_self⟩
        · exact Or.inl hj
      · exact Or.inr ⟨t,List.mem_cons_of_mem _ ht⟩

theorem run_spec (hc : Affine c) (hx : MinAt p c x) (hs : Correct p c step)
    (order : List A) (ho : ∀ i, i ∈ order) :
    let z := run c x step order
    MinAt p c z.point ∧ Extreme p z.point ∧ z.calls = 1 + order.length := by
  have h0 : Good p c (c x) ⟨x,[],1⟩ :=
    ⟨⟨hx.1,rfl,by simp⟩,initial_face hc hx⟩
  obtain ⟨⟨hm,hf⟩,he,hi⟩ := fold_spec hs h0 order
  refine ⟨⟨hm.1,fun y hy => hm.2.1.trans_le (hx.2 y hy)⟩,?_,he⟩
  intro y z hy hz h i
  obtain ⟨t,ht⟩ := hi i (Or.inl (ho i))
  have h' := (hf _ _ _ hm hy hz h).1
  exact (h'.2.2 _ ht).trans (hm.2.2 _ ht).symm

end LightEFTSpanners.CoordinateMin
