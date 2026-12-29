import UniqueShortestPaths.Shifts
import Mathlib.Order.Extension.Linear

/-! Footnote 12. A cycle consists of one edge and the distinct vertices
of a simple return word, ending at the tail of that edge. A self-loop
is the one-vertex case. Use the paper's actual split/delete relation. -/
noncomputable section
namespace UniqueShortestPaths.Dag
open Set Relation
open scoped Classical
variable {V I : Type*} {S A : Set (Path V)}

def edgeWord (e : V × V) : Path V := .step e.1 (.last e.2)
def covers (S : Set (Path V)) (e : V × V) := ∃ p ∈ S, e ∈ p.sides
def cyclic (S : Set (Path V)) :=
  ∃ p : Path V, p.Simple ∧
    Subsystem S (edgeWord '' {e | e ∈ (Path.step p.target p).sides})

/-- Expose the one-step words of a chosen path, preserving all old
adjacencies and every one-step word already exposed. -/
theorem expose (h : Subsystem S A) (p : Path V) (hp : p ∈ A) :
    ∃ B, Subsystem S B ∧
      (∀ e, covers A e → covers B e) ∧
      (∀ e, edgeWord e ∈ A → edgeWord e ∈ B) ∧
      ∀ e ∈ p.sides, edgeWord e ∈ B := by
  induction p generalizing A with
  | last => exact ⟨_,h,fun _ => id,fun _ => id,by simp [Path.sides]⟩
  | step a p ih =>
    cases p with
    | last b =>
      refine ⟨_,h,fun _ => id,fun _ => id,?_⟩
      intro e he
      obtain rfl := List.mem_singleton.mp he
      exact hp
    | step b q =>
      let u := Path.step b q
      let r := Path.step a u
      let e := edgeWord (a,b)
      let C := insert e (insert u (A \ {r}))
      have hc : Subsystem S C := h.split (p := e) (q := u) hp rfl rfl (by simp [e,edgeWord,Path.nodes])
        (by cases q <;> simp [u,Path.nodes])
      obtain ⟨B,hb,h₁,h₂,h₃⟩ := ih hc (.inr (.inl rfl))
      have prev (d) (hd : edgeWord d ∈ A) : edgeWord d ∈ C := by
        have hn : edgeWord d ≠ r := by
          intro h
          have ht := congrArg (fun p => p.nodes.length) h
          cases q <;> simp [r,u,edgeWord,Path.nodes] at ht
        exact .inr (.inr ⟨hd,hn⟩)
      refine ⟨B,hb,?_,fun d hd => h₂ d (prev d hd),?_⟩
      · rintro d ⟨v,hv,hd⟩
        apply h₁
        by_cases he : v = r
        · subst v
          rcases List.mem_cons.mp hd with hd|hd
          · exact ⟨e,.inl rfl,List.mem_singleton.mpr hd⟩
          exact ⟨u,.inr (.inl rfl),hd⟩
        exact ⟨v,.inr (.inr ⟨hv,he⟩),hd⟩
      intro d hd
      rcases List.mem_cons.mp hd with rfl|hd
      · exact h₂ _ (.inl rfl)
      exact h₃ d hd

theorem together (L : List (V × V)) (h : Subsystem S A) (hc : ∀ e ∈ L, covers A e) :
    ∃ B, Subsystem S B ∧ (∀ e, edgeWord e ∈ A → edgeWord e ∈ B) ∧
      ∀ e ∈ L, edgeWord e ∈ B := by
  induction L generalizing A with
  | nil => exact ⟨A,h,fun _ => id,by simp⟩
  | cons d L ih =>
    obtain ⟨p,hp,hd⟩ := hc d (.head _)
    obtain ⟨C,hC,keep,prev,all⟩ := expose h p hp
    obtain ⟨B,hB,k,a⟩ := ih hC (fun e he => keep e (hc e (.tail _ he)))
    refine ⟨B,hB,fun e he => k e (prev e he),?_⟩
    intro e he
    rcases List.mem_cons.mp he with rfl|he
    · exact k _ (all _ hd)
    exact a e he

def route (S : Set (Path V)) (x y : V) :=
  ∃ p : Path V, p.source = x ∧ p.target = y ∧ p.Simple ∧ ∀ e ∈ p.sides, covers S e

theorem suffix {x : V} {p : Path V} (hs : p.Simple)
    (hall : ∀ e ∈ p.sides, covers S e) (hx : x ∈ p.nodes) : route S x p.target := by
  induction p with
  | last a =>
    obtain rfl := List.mem_singleton.mp hx
    exact ⟨_,rfl,rfl,hs,hall⟩
  | step a q ih =>
    rcases List.mem_cons.mp hx with rfl|hx
    · exact ⟨_,rfl,rfl,hs,hall⟩
    exact ih (List.nodup_cons.mp hs).2 (fun e he => hall e (.tail _ he)) hx

def R (S : Set (Path V)) (x y : V) := covers S (x,y)

theorem simple_route {x y : V} (h : ReflTransGen (R S) x y) : route S x y := by
  induction h using ReflTransGen.head_induction_on with
  | refl => exact ⟨.last _,rfl,rfl,by simp [Path.Simple,Path.nodes],by simp [Path.sides]⟩
  | @head a b hab _ ih =>
    obtain ⟨p,rfl,rfl,hs,hall⟩ := ih
    by_cases hx : a ∈ p.nodes
    · exact suffix hs hall hx
    refine ⟨.step a p,rfl,rfl,List.nodup_cons.mpr ⟨hx,hs⟩,?_⟩
    intro e he
    rcases List.mem_cons.mp he with rfl|he
    · exact hab
    exact hall _ he

theorem no_return (hn : ¬ cyclic S) {x y : V} (h : R S x y) :
    ¬ ReflTransGen (R S) y x := by
  intro back
  obtain ⟨p,rfl,rfl,hs,hall⟩ := simple_route back
  apply hn
  obtain ⟨B,hB,_,all⟩ := together (Path.step p.target p).sides
    (Subsystem.refl (S := S)) (by
      intro e he
      rcases List.mem_cons.mp he with rfl|he
      · exact h
      exact hall _ he)
  exact ⟨p,hs,hB.subset (by rintro _ ⟨e,he,rfl⟩; exact all e he)⟩

theorem order (hn : ¬ cyclic S) : ∃ o : LinearOrder V, ∀ x y, R S x y → o.lt x y := by
  let L := ReflTransGen (R S)
  let _ : PartialOrder V := {
    le := L
    le_refl := fun _ => .refl
    le_trans := fun _ _ _ a b => a.trans b
    le_antisymm := by
      intro x y h k
      rcases h.cases_head with he|⟨z,hz,hy⟩
      · exact he
      exact (no_return hn hz (hy.trans k)).elim }
  let o : LinearOrder V := inferInstanceAs (LinearOrder (LinearExtension V))
  refine ⟨o,fun x y h => ?_⟩
  have hl : toLinearExtension x ≤ toLinearExtension y :=
    toLinearExtension.monotone (show x ≤ y from ReflTransGen.single h)
  exact lt_of_le_of_ne hl (fun he => no_return hn h (by rw [show x = y from he]))

theorem inherit [LinearOrder V] (h : Subsystem S A) (hs : ∀ p ∈ S, Shift.up p) :
    ∀ p ∈ A, Shift.up p := by
  induction h with
  | refl => exact hs
  | subset _ sub ih => exact fun p hp => ih p (sub hp)
  | @split A p q r _ hr he hj _ _ ih =>
    have hu := ih r hr
    rintro w (hw|hw|hw)
    · change w = p at hw
      subst w
      unfold Shift.up at hu
      rw [← hj,Path.join_nodes _ _ he] at hu
      exact (List.pairwise_append.mp hu).1
    · change w = q at hw
      subst w
      unfold Shift.up at hu
      rw [← hj,Path.join_suffix] at hu
      exact (List.pairwise_append.mp hu).2.1
    exact ih w hw.1
  | delete v _ ih =>
    rintro q ⟨p,hp,he⟩
    unfold Shift.up
    rw [← he]
    exact (ih p hp).sublist (List.filter_sublist)

theorem footnote12 (P : I → Path V) : Acyclic P ↔ ¬ cyclic (range P) := by
  constructor
  · rintro ⟨o,h⟩ ⟨p,_,hc⟩
    let _ := o
    have hu := inherit hc (by rintro _ ⟨i,rfl⟩; exact h i)
    have hf : Shift.up (Path.step p.target p) := by
      apply Shift.ascent
      intro e he
      exact Shift.forward (hu (edgeWord e) ⟨e,he,rfl⟩) e (List.mem_singleton.mpr rfl)
    exact (lt_irrefl p.target) ((List.pairwise_cons.mp hf).1 _ p.target_mem)
  intro hn
  obtain ⟨o,h⟩ := order hn
  let _ := o
  exact ⟨o,fun i => Shift.ascent fun e he => h _ _ ⟨P i,⟨i,rfl⟩,he⟩⟩

end UniqueShortestPaths.Dag
end
