import RestorableShortestPaths.CoreWalk

/-!
# Tiebreaking schemes (Definitions 12–18)

The only arithmetic required for the structural result is addition and an
order compatible with addition in both directions. In particular this covers
real-valued weights as well as the scaled integer construction. For a given
reachable pair `Opt` asks for the unique directed minimum among all walks,
which must also be hop-shortest. There are no restrictions on how different
ordered pairs relate under reversal.
-/

namespace RestorableShortestPaths

open Lean.Grind Std

universe u w

abbrev Scheme (V : Type u) := V → V → Route V
abbrev Family (V : Type u) := Route V → Scheme V

variable {V : Type u} {W : Type w} {G : Graph V} {s t u v x y : V}
  {p q r : Route V} {e : Arc V} {π : Scheme V} {ρ : Family V} {f : Nat}

structure Tiebreaking (G : Graph V) (π : Scheme V) : Prop where
  hit : ∀ {s t}, Reach G s t → Shortest G s t (π s t)
  miss : ∀ {s t}, ¬ Reach G s t → π s t = []

def Symmetric (G : Graph V) (π : Scheme V) : Prop :=
  ∀ s t, Reach G s t → π s t = rev (π t s)

def Consistent (G : Graph V) (π : Scheme V) : Prop :=
  ∀ {s t u v : V} {a b c : Route V},
    Walk G s u a → Walk G u v b → Walk G v t c → π s t = a ++ b ++ c → π u v = b

/-- Restoration at one deletion, with both preselected paths directed
towards the midpoint. Concatenation is evaluated in the surviving graph. -/
def Restores (G : Graph V) (π : Scheme V) (e : Arc V) (s t : V) : Prop :=
  ∃ x, Reach G s x ∧ Reach G t x ∧
    Shortest (G.delete e) s t (π s x ++ rev (π t x))

/-- A list of faults is valid when each is an edge of the original graph.
Repeated presentations have the same effect as the underlying set. -/
def Valid (G : Graph V) (F : Route V) : Prop := ∀ a ∈ F, G.adj a.1 a.2

theorem Valid.cons (h : Valid G p) (he : G.adj e.1 e.2) : Valid G (e :: p) := by
  intro a ha
  rcases List.mem_cons.mp ha with rfl | ha
  · exact he
  · exact h a ha

def RPTS (G : Graph V) (f : Nat) (ρ : Family V) : Prop :=
  ∀ F, Valid G F → F.length ≤ f → Tiebreaking (G.without F) (ρ F)

def FamilyConsistent (G : Graph V) (f : Nat) (ρ : Family V) : Prop :=
  ∀ F, Valid G F → F.length ≤ f → Consistent (G.without F) (ρ F)

def Stable (G : Graph V) (f : Nat) (ρ : Family V) : Prop :=
  ∀ F, Valid G F → F.length < f → ∀ e : Arc V, G.adj e.1 e.2 →
    ∀ s t, Avoids (ρ F s t) e → ρ F s t = ρ (e :: F) s t

/-- For every choice of a last failure `e`, the proper subset obtained
by omitting it works. We only request a path if the endpoints remain joined. -/
def Restorable (G : Graph V) (f : Nat) (ρ : Family V) : Prop :=
  ∀ F, Valid G F → F.length < f → ∀ e : Arc V, (G.without F).adj e.1 e.2 →
    ∀ s t, Reach (G.without (e :: F)) s t → Restores (G.without F) (ρ F) e s t

variable [AddCommMonoid W] {wgt : Arc V → W}

def cost (wgt : Arc V → W) : Route V → W
  | [] => 0
  | a :: p => wgt a + cost wgt p

@[simp] theorem cost_nil : cost wgt [] = 0 := rfl

@[simp] theorem cost_cons : cost wgt (e :: p) = wgt e + cost wgt p := rfl

@[simp] theorem cost_single : cost wgt [e] = wgt e := AddCommMonoid.add_zero _

@[simp] theorem cost_append : cost wgt (p ++ q) = cost wgt p + cost wgt q := by
  induction p with
  | nil => simp [AddCommMonoid.zero_add]
  | cons a p ih => simp [ih, AddCommMonoid.add_assoc]

def Antisymmetric (G : Graph V) (r : Arc V → W) : Prop :=
  ∀ {x y}, G.adj x y → r (x,y) + r (y,x) = 0

def perturbed (base : W) (r : Arc V → W) (a : Arc V) : W := base + r a

/-- Reversal cancels precisely the perturbation, not the original weight. -/
theorem Antisymmetric.reverse {δ : Arc V → W} (ha : Antisymmetric G δ) (hw : Walk G s t p) :
    cost δ p + cost δ (rev p) = 0 := by
  induction hw with
  | nil => exact AddCommMonoid.add_zero _
  | @cons s v t p hadj hw ih =>
    rw [rev_cons, cost_append, cost_cons, cost_single, AddCommMonoid.add_assoc,
      ← AddCommMonoid.add_assoc (cost δ p), ih, AddCommMonoid.zero_add]
    exact ha hadj

variable [LE W]

structure Opt (G : Graph V) (wgt : Arc V → W) (s t : V) (p : Route V) : Prop where
  shortest : Shortest G s t p
  min : ∀ q, Walk G s t q → cost wgt p ≤ cost wgt q
  unique : ∀ q, Walk G s t q → cost wgt q ≤ cost wgt p → q = p

structure Generated (G : Graph V) (wgt : Arc V → W) (π : Scheme V) : Prop where
  hit : ∀ {s t}, Reach G s t → Opt G wgt s t (π s t)
  miss : ∀ {s t}, ¬ Reach G s t → π s t = []

def Generates (G : Graph V) (f : Nat) (wgt : Arc V → W) (ρ : Family V) : Prop :=
  ∀ F, Valid G F → F.length ≤ f → Generated (G.without F) wgt (ρ F)

structure ATW (G : Graph V) (f : Nat) (base : W) (δ : Arc V → W) : Prop where
  anti : Antisymmetric G δ
  tie : ∀ F, Valid G F → F.length ≤ f → ∀ s t, Reach (G.without F) s t →
    ∃ p, Opt (G.without F) (perturbed base δ) s t p

theorem Generated.scheme (h : Generated G wgt π) : Tiebreaking G π :=
  ⟨fun hr => (h.hit hr).shortest,h.miss⟩

theorem Opt.eq (hp : Opt G wgt s t p) (hq : Opt G wgt s t q) : p = q :=
  hq.unique _ hp.shortest.walk (hp.min _ hq.shortest.walk)

theorem Opt.delete (hp : Opt G wgt s t p) (ha : Avoids p e) :
    Opt (G.delete e) wgt s t p :=
  ⟨hp.shortest.delete ha,fun _ hw => hp.min _ hw.of_delete.1,
    fun _ hw => hp.unique _ hw.of_delete.1⟩

theorem Generated.stable (h : Generated G wgt π) {π' : Scheme V}
    (h' : Generated (G.delete e) wgt π') (ha : Avoids (π s t) e) : π s t = π' s t := by
  by_cases hr : Reach G s t
  · have hd := (h.hit hr).delete ha
    exact hd.eq (h'.hit hd.shortest.walk.reach)
  · have hr' : ¬ Reach (G.delete e) s t := fun ⟨_,hw⟩ => hr hw.of_delete.1.reach
    rw [h.miss hr, h'.miss hr']

theorem Generates.stable (h : Generates G f wgt ρ) : Stable G f ρ := by
  intro F hF hf e he s t ha
  exact (h F hF (Nat.le_of_lt hf)).stable (h (e :: F) (hF.cons he) hf) ha

theorem Generates.rpts (h : Generates G f wgt ρ) : RPTS G f ρ :=
  fun F hF hf => (h F hF hf).scheme

/-- Presentations of the same surviving graph give identical choices, even
when the order and direction of fault edges differ. -/
theorem Generates.ext (h : Generates G f wgt ρ) {F F' : Route V}
    (hv : Valid G F) (hf : F.length ≤ f) (hv' : Valid G F') (hf' : F'.length ≤ f)
    (he : G.without F = G.without F') : ρ F = ρ F' := by
  have h₁ := h F hv hf
  have h₂ := h F' hv' hf'
  rw [← he] at h₂
  funext s t
  by_cases hr : Reach (G.without F) s t
  · exact (h₁.hit hr).eq (h₂.hit hr)
  · rw [h₁.miss hr, h₂.miss hr]

theorem ATW.generate {δ : Arc V → W} {base : W} (h : ATW G f base δ) :
    ∃ ρ, Generates G f (perturbed base δ) ρ := by
  classical
  let sel (F : Route V) (s t : V) :=
    if hh : ∃ p, Opt (G.without F) (perturbed base δ) s t p then hh.choose else []
  refine ⟨sel, ?_⟩
  intro F hv hf
  constructor
  · intro s t hr
    have he := h.tie F hv hf s t hr
    simp only [sel, dite_eq_left he]
    exact he.choose_spec
  · intro s t hr
    have he : ¬ ∃ p, Opt (G.without F) (perturbed base δ) s t p :=
      fun ⟨_,hp⟩ => hr hp.shortest.walk.reach
    simp only [sel, dite_eq_right he]

variable [IsPreorder W] [OrderedAdd W]

theorem Opt.left (h : Opt G wgt s t (p ++ q)) (hp : Walk G s u p) (hq : Walk G u t q) :
    Opt G wgt s u p := by
  refine ⟨h.shortest.left hp hq,?_,?_⟩
  · intro a ha
    apply (OrderedAdd.add_le_left_iff (cost wgt q)).mpr
    rw [← cost_append, ← cost_append]
    exact h.min _ (ha.append hq)
  · intro a ha hle
    apply List.append_cancel_right (bs := q)
    apply h.unique _ (ha.append hq)
    rw [cost_append, cost_append]
    exact OrderedAdd.add_le_left hle _

theorem Opt.right (h : Opt G wgt s t (p ++ q)) (hp : Walk G s u p) (hq : Walk G u t q) :
    Opt G wgt u t q := by
  refine ⟨h.shortest.right hp hq,?_,?_⟩
  · intro a ha
    apply (OrderedAdd.add_le_right_iff (cost wgt p)).mpr
    rw [← cost_append, ← cost_append]
    exact h.min _ (hp.append ha)
  · intro a ha hle
    apply List.append_cancel_left (as := p)
    apply h.unique _ (hp.append ha)
    rw [cost_append, cost_append]
    exact OrderedAdd.add_le_right _ hle

theorem Generated.consistent (h : Generated G wgt π) : Consistent G π := by
  intro s t u v a b c ha hb hc he
  have hs := h.hit (((ha.append hb).append hc).reach)
  rw [he] at hs
  exact (h.hit hb.reach).eq ((hs.left (ha.append hb) hc).right ha hb)

theorem Generates.consistent (h : Generates G f wgt ρ) : FamilyConsistent G f ρ :=
  fun F hF hf => (h F hF hf).consistent

end RestorableShortestPaths
