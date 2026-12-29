import SubsetFT.ArcSearch
/-! A counterexample to the subtree containment step of Proposition 25.
Labels r,y,f,g,z,q,s,t,a,b are 0,1,2,3,4,5,6,7,8,9 respectively. -/
namespace SubsetFT.Outside
inductive arc : Rel 10 where
  | ry : arc 0 1
  | yf : arc 1 2
  | fg : arc 2 3
  | gz : arc 3 4
  | zq : arc 4 5
  | ys : arc 1 6
  | gt : arc 3 7
  | ra : arc 0 8
  | ab : arc 8 9
  | bt : arc 9 7

def weight : Cost 10 Nat := fun i j => if i.val ≥ 8 ∨ j.val ≥ 8 then 2 else 1
def trunk (H : Rel 10) := H 0 1 ∧ H 1 2 ∧ H 2 3
def bypass (H : Rel 10) := H 0 8 ∧ H 8 9 ∧ H 9 7
def shape (H : Rel 10) (v : Fin 10) (d : Nat) : Prop :=
  match v.val with
  | 0 => d = 0
  | 1 => d = 1 ∧ H 0 1
  | 2 => d = 2 ∧ H 0 1 ∧ H 1 2
  | 3 => d = 3 ∧ trunk H
  | 4 => d = 4 ∧ trunk H ∧ H 3 4
  | 5 => d = 5 ∧ trunk H ∧ H 3 4 ∧ H 4 5
  | 6 => d = 2 ∧ H 0 1 ∧ H 1 6
  | 7 => (d = 4 ∧ trunk H ∧ H 3 7) ∨ (d = 6 ∧ bypass H)
  | 8 => d = 2 ∧ H 0 8
  | _ => d = 4 ∧ H 0 8 ∧ H 8 9

theorem classify {H : Rel 10} {v d} (sub : Sub H arc)
    (q : Walk H weight 0 v d) : shape H v d := by
  induction q with
  | nil => rfl
  | @step x y b _ e ih =>
    cases sub e <;> simp [shape,trunk,bypass,weight] at ih ⊢ <;> grind

theorem outside {u : Fin 10} {d} (h : Walk arc weight 1 u d) : u ≠ 0 ∧ u ≠ 8 ∧ u ≠ 9 := by
  induction h with
  | nil => decide
  | step _ e ih => cases e <;> first | decide | exact False.elim (ih.1 rfl) |
      exact False.elim (ih.2.1 rfl)

def failed := cut arc (.vertex 2)

theorem original : Best arc weight 0 7 4 := by
  refine ⟨.step (.step (.step (.step .nil arc.ry) arc.yf) arc.fg) arc.gt,?_⟩
  intro d p
  have h := classify (fun _ _ e => e) p
  change (_ ∧ trunk arc ∧ arc 3 7) ∨ (_ ∧ bypass arc) at h
  rcases h with h|h <;> have := h.1 <;> omega

theorem replacement : Best failed weight 0 7 6 ∧
    ∀ H, Sub H failed → ∀ d, Walk H weight 0 7 d → d = 6 ∧ bypass H := by
  have all : ∀ H, Sub H failed → ∀ d, Walk H weight 0 7 d → d = 6 ∧ bypass H := by
    intro H sub d p
    have h := classify (fun _ _ e => (sub e).1) p
    change (d = 4 ∧ trunk H ∧ H 3 7) ∨ _ at h
    exact h.resolve_left (fun l => (sub l.2.1.2.1).2.2 rfl)
  refine ⟨⟨?_,fun _ p => Nat.le_of_eq (all _ (fun _ _ e => e) _ p).1.symm⟩,all⟩
  have a : failed 0 8 := ⟨arc.ra,by simp [live]⟩
  have b : failed 8 9 := ⟨arc.ab,by simp [live]⟩
  have c : failed 9 7 := ⟨arc.bt,by simp [live]⟩
  exact .step (.step (.step .nil a) b) c


/-- Both interior endpoints of a mandatory detour arc are outside every
possible root subtree at y. The two target groups attach at y,g and z,z. -/
theorem containment_fails :
    Positive arc weight ∧ Best arc weight 0 7 4 ∧ Best failed weight 0 7 6 ∧
    (∀ H, Sub H failed → ∀ d, Walk H weight 0 7 d → bypass H) ∧
    (∃ p, Out arc (tree arc p) weight 0) ∧
    ∀ p, Out arc (tree arc p) weight 0 →
      (trunk (tree arc p) ∧ tree arc p 3 4 ∧ tree arc p 4 5 ∧
        tree arc p 1 6 ∧ tree arc p 3 7) ∧
      ¬Below arc weight 0 p 1 8 ∧ ¬Below arc weight 0 p 1 9 := by
  have pos : Positive arc weight := by intro i j _;unfold weight; split <;> decide
  have q : Best arc weight 0 5 5 := by
    refine ⟨.step (.step (.step (.step (.step .nil arc.ry) arc.yf) arc.fg) arc.gz) arc.zq,?_⟩
    intro d w
    have h : d = 5 ∧ trunk arc ∧ arc 3 4 ∧ arc 4 5 := classify (fun _ _ e => e) w
    exact Nat.le_of_eq h.1.symm
  have s : Best arc weight 0 6 2 := by
    refine ⟨.step (.step .nil arc.ry) arc.ys,?_⟩
    intro d w
    have h : d = 2 ∧ arc 0 1 ∧ arc 1 6 := classify (fun _ _ e => e) w
    exact Nat.le_of_eq h.1.symm
  refine ⟨pos,original,replacement.1,fun H h _ w => (replacement.2 H h _ w).2,
    makeTree pos 0,?_⟩
  intro p h
  let T := tree arc p
  have b : 5 = 5 ∧ trunk T ∧ T 3 4 ∧ T 4 5 := classify h.1 (h.2 q)
  have a : 2 = 2 ∧ T 0 1 ∧ T 1 6 := classify h.1 (h.2 s)
  have c : (4 = 4 ∧ trunk T ∧ T 3 7) ∨ (4 = 6 ∧ bypass T) := classify h.1 (h.2 original)
  refine ⟨⟨b.2.1,b.2.2.1,b.2.2.2,a.2.2,(c.resolve_right (by simp)).2.2⟩,?_,?_⟩
  · rintro ⟨_,_,_,z,_⟩
    exact (outside (z.mono h.1)).2.1 rfl
  · rintro ⟨_,_,_,z,_⟩
    exact (outside (z.mono h.1)).2.2 rfl
end SubsetFT.Outside
