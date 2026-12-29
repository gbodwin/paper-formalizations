import VeryFaulty.Diagnostics

/-! An all-shortest-path statement for a positive-cost failed edge.
The replacement walk records its actual ordered traversals. -/
namespace VeryFaulty.Weighted
open Finset
variable {V : Type} [DecidableEq V] {G : U V} {w : Sym2 V → ℝ}
  {s t z u v : V} {f : Sym2 V} {a : D} {P : List (V × V)}

noncomputable def val (d : D) := (ofLex d).1
@[simp] theorem val_add (a b : D) : val (a+b) = val a + val b := rfl
@[simp] theorem val_zero : val 0 = 0 := rfl
@[simp] theorem val_len (r : ℝ) : val (len r) = r := rfl

/-- An optimal original walk crossing the fault once. Every simple shortest
path using the fault has this split. -/
def Uses (G : U V) (w : Sym2 V → ℝ) (s z : V) (f : Sym2 V) : Prop :=
  ∃ u v a b, f = edge u v ∧ Route edge (G.erase f) w s u a ∧
    Route edge (G.erase f) w v z b ∧
    ∀ ⦃c⦄, Route edge G w s z c → val a + w f + val b ≤ val c

omit [DecidableEq V] in
inductive Trace (G : U V) (w : Sym2 V → ℝ) (s : V) : V → D → List (V × V) → Prop
  | nil : Trace G w s s 0 []
  | step {x y : V} {a : D} {P : List (V × V)} :
    Trace G w s x a P → edge x y ∈ G →
      Trace G w s y (a + len (w (edge x y))) ((x,y)::P)

omit [DecidableEq V] in
theorem Trace.route (p : Trace G w s t a P) : Route edge G w s t a := by
  induction p with
  | nil => exact .nil
  | step _ h ih => exact ih.step h

theorem self_clean (hw : ∀ e ∈ G, 0 ≤ w e) (hf : 0 < w f) (s : V) :
    ¬Uses G w s s f := by
  rintro ⟨u,v,a,b,_,p,q,h⟩
  have ha : 0 ≤ val a := project (p.nonneg (fun e he => hw e (mem_erase.mp he).2))
  have hb : 0 ≤ val b := project (q.nonneg (fun e he => hw e (mem_erase.mp he).2))
  have le := h .nil
  rw [val_zero] at le
  linarith

theorem separate (hw : ∀ e ∈ G, 0 ≤ w e) (hf : 0 < w f)
    {b c : D} (p : Route edge (G.erase f) w s z b)
    (q : Route edge (G.erase f) w z t c)
    (best : ∀ ⦃d⦄, Route edge (G.erase f) w s t d → val b + val c ≤ val d)
    (hs : Uses G w s z f) (ht : Uses G w t z f) : False := by
  obtain ⟨u,v,x,y,he,r,l,hr⟩ := hs
  obtain ⟨u',v',x',y',he',r',l',hr'⟩ := ht
  have aa := hr (p.mono (erase_subset _ _))
  have bb := hr' (q.rev.mono (erase_subset _ _))
  rcases Sym2.eq_iff.mp (he.symm.trans he') with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · have hy : 0 ≤ val y := project (l.nonneg fun e h => hw e (mem_erase.mp h).2)
    have hy' : 0 ≤ val y' := project (l'.nonneg fun e h => hw e (mem_erase.mp h).2)
    have h := best (r.join r'.rev)
    rw [val_add] at h
    linarith
  · have h := hr ((r.join l').mono (erase_subset _ _))
    have h' := hr' ((r'.join l).mono (erase_subset _ _))
    rw [val_add] at h h'
    linarith

def Crossing42 (G : U V) (w : Sym2 V → ℝ) (s t : V) (f : Sym2 V)
    (P : List (V × V)) : Prop :=
  ∃ e ∈ P, ¬Uses G w s e.1 f ∧ ¬Uses G w t e.2 f

theorem propagate42 (hw : ∀ e ∈ G, 0 ≤ w e) (hf : 0 < w f)
    (p : Trace (G.erase f) w s z a P)
    (hn : ¬ Crossing42 G w s t f P) {b : D} (q : Route edge (G.erase f) w z t b)
    (best : ∀ ⦃d⦄, Route edge (G.erase f) w s t d → val a + val b ≤ val d) :
    ¬Uses G w s z f ∧ (s = z ∨ Uses G w t z f) := by
  induction p generalizing b with
  | nil => exact ⟨self_clean hw hf _,.inl rfl⟩
  | @step x y a P r h ih =>
    have nn : ¬Crossing42 G w s t f P := by
      rintro ⟨e,he,hx,hy⟩
      exact hn ⟨e,List.mem_cons_of_mem _ he,hx,hy⟩
    have old := ih nn ((Route.step .nil h).join q) (by
      intro d w
      simpa only [val_add,val_zero,zero_add,add_assoc] using best w)
    have hy : Uses G w t y f := by
      by_contra h'
      exact hn ⟨(x,y),by simp,old.1,h'⟩
    exact ⟨fun hx => separate hw hf (r.route.step h) q best hx hy,.inr hy⟩

theorem lemma42_pos (hw : ∀ e ∈ G, 0 ≤ w e) (hf : 0 < w f) (hst : s ≠ t)
    (p : Trace (G.erase f) w s t a P)
    (best : ∀ ⦃d⦄, Route edge (G.erase f) w s t d → val a ≤ val d) :
    Crossing42 G w s t f P := by
  by_contra hn
  have h := propagate42 hw hf p hn .nil (by simpa using best)
  exact self_clean hw hf t (h.2.resolve_left hst)
end VeryFaulty.Weighted

namespace VeryFaulty.Diagnostics.Zero
open Weighted Finset

theorem use42 (s : V) (hs : s = 0 ∨ s = 3) : Uses G w s 1 fault := by
  have he : edge s 2 ∈ G.erase fault := by rcases hs with rfl|rfl <;> decide
  refine ⟨2,1,_,_,rfl,Route.step .nil he,.nil,?_⟩
  intro c p
  have h : 0 ≤ val c := project (p.nonneg (fun _ _ => le_rfl))
  simpa [w] using h

/-- The same predicate proved for a positive failed edge fails for real
costs alone when that edge has zero cost. -/
theorem zero42 :
    ∃ a P, Trace (G.erase fault) w 0 3 a P ∧
      (∀ ⦃d⦄, Route edge (G.erase fault) w 0 3 d → val a ≤ val d) ∧
      ¬ Crossing42 G w 0 3 fault P := by
  have e : edge 0 1 ∈ G.erase fault := by decide
  have h : edge 1 3 ∈ G.erase fault := by decide
  refine ⟨_,_,(Trace.step .nil e).step h,?_,?_⟩
  · intro d p
    have hh : 0 ≤ val d := project (p.nonneg (fun _ _ => le_rfl))
    simpa [w] using hh
  · rintro ⟨z,hz,hx,hy⟩
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl
    · exact hx (use42 0 (.inl rfl))
    · exact hy (use42 3 (.inr rfl))

/-- Consistent secondary costs on this zero-cost instance.
A base optimum traverses the failed edge. The displayed replacement is
optimal under the same secondary costs. -/
def A : Edges V := {(0,1),(1,3),(0,2),(3,2),(2,1)}
def tie : Cost V := fun e =>
  if e = (0,1) then 4 else if e = (3,2) then 8 else 1

def label (failed : Bool) (x : V) := if x = 0 then 0 else if x = 2 then 1
  else if x = 1 then (if failed then 4 else 2) else if failed then 5 else 3

theorem secondary :
    (∀ i, i ∈ G ↔ ∃ e ∈ A, edge e.1 e.2 = i) ∧
    Walk A tie 0 3 3 ∧ (∀ d, Walk A tie 0 3 d → 3 ≤ d) ∧
    Walk (A.erase (2,1)) tie 0 3 5 ∧ (∀ d, Walk (A.erase (2,1)) tie 0 3 d → 5 ≤ d) := by
  have e : ((0,2) : V × V) ∈ A := by decide
  have h : ((2,1) : V × V) ∈ A := by decide
  have j : ((1,3) : V × V) ∈ A := by decide
  have k : ((0,1) : V × V) ∈ A.erase (2,1) := by decide
  have m : ((1,3) : V × V) ∈ A.erase (2,1) := by decide
  refine ⟨?_,((Walk.forward .nil e).forward h).forward j,?_,(Walk.forward .nil k).forward m,?_⟩
  · intro i
    induction i using Sym2.inductionOn with
    | _ a b =>
      revert a b
      decide
  · intro d p
    have fe : Feasible A tie (label false) := by unfold Feasible; decide
    simpa [label] using potential fe p
  · intro d p
    have fe : Feasible (A.erase (2,1)) tie (label true) := by unfold Feasible; decide
    simpa [label] using potential fe p
end VeryFaulty.Diagnostics.Zero

namespace VeryFaulty.Diagnostics.Diamond
open Source Finset
def branch (b : Bool) : V := if b then 1 else 2
def treeVertices (b : Bool) : Finset V := {0,branch b,3}
def reduced (b : Bool) (x y : V) : Prop := R x y ∧ y ∉ treeVertices b

theorem real_choices (b : Bool) :
    Best R 0 3 2 ∧ R 0 (branch b) ∧ R (branch b) 3 ∧
    ∀ x, R 0 x → R x 3 → x = branch true ∨ x = branch false := by
  have h : R 0 (branch b) ∧ R (branch b) 3 := by unfold R; cases b <;> decide
  refine ⟨⟨.step h.1 (.step h.2 (.nil _)),?_⟩,h.1,h.2,by unfold R; decide⟩
  intro n p
  cases p with
  | step e p =>
    cases p with
    | nil => exact (show ¬R 0 3 by unfold R; decide) e |>.elim
    | step _ _ => omega

theorem blocked (b : Bool) (H : Edges V)
    (h : ∀ x, (x,3) ∈ H → x = branch b ∨ reduced b x 3) :
    ¬Sourcewise R false {0} 1 H := by
  let K : Edges V := {(branch b,branch b)}
  have p : Path (alive R false K) 0 3 2 := by
    apply Path.step (y := branch (!b))
    · cases b <;> simp [K,branch,alive,hit,R]
    · apply Path.step _ (.nil _)
      cases b <;> simp [K,branch,alive,hit,R]
  have last' (s : V) (n : ℕ) (q : Path (alive (arcs false H) false K) s 3 n) : s = 3 := by
    induction n generalizing s with
    | zero => cases q; rfl
    | succ n ih =>
      cases q with
      | step e q =>
        obtain rfl := ih _ q
        have h₁ := (h s (e.1.resolve_right (by simp))).resolve_right
          (fun g => g.2 (by simp [treeVertices]))
        subst s
        exact (e.2 _ (mem_singleton_self _) (.inl ⟨rfl,.inl rfl⟩)).elim
  intro sw
  obtain ⟨a,_,q⟩ := shortest p
  have eq := last' _ _ (sw.2 (mem_singleton_self _) K (by simp [K]) q)
  contradiction

theorem repaired_branch (b : Bool) :
    Path (prune R 3 ((treeVertices b).erase 3) {branch b}) 0 3 2 := by
  apply Path.step (y := branch (!b))
  · cases b <;> simp [prune,branch,treeVertices,R]
  · apply Path.step _ (.nil _)
    cases b <;> simp [prune,branch,treeVertices,R]
end VeryFaulty.Diagnostics.Diamond
