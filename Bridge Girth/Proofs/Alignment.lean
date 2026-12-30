import Lead
set_option autoImplicit false
namespace Bridge.Clean.Hop
open Dye
variable {P V : Type} {s : Rows P V} {E : Edge P V} {A : P → P → Prop}
  {ps : List P} {vs : List V} {n p k T m L H i j c : Nat} {r q a : P} {x y z : V}

/-- Earlier reachability, allowing zero steps and repeated row labels. -/
inductive Prior (E : Edge P V) (A : P → P → Prop) (r : P) (x : V) : V → Prop
| same : Prior E A r x x
| step {q : P} {y z : V} : Prior E A r x y → A q r → E q y z → Prior E A r x z

def Separated (E : Edge P V) (A : P → P → Prop) :=
  ∀ ⦃r x y⦄, E r x y → Prior E A r x y → False

theorem sequence (h : Prior E A r x y) :
    ∃ (m : Nat) (v : Nat → V) (e : Nat → P), v 0 = x ∧ v m = y ∧
    ∀ i, i < m → A (e i) r ∧ E (e i) (v i) (v (i+1)) := by
  induction h with
  | same => exact ⟨0,fun _ => x,fun _ => r,rfl,rfl,by intros; omega⟩
  | @step q u w _ pr ed ih =>
    obtain ⟨m,v,e,hx,hu,ok⟩ := ih
    refine ⟨m+1,fun i => if i=m+1 then w else v i,fun i => if i=m then q else e i,
      by simp [hx],by simp,?_⟩
    intro i hi
    by_cases eq : i=m
    · subst i; simp [hu,pr,ed]
    simpa [eq,show i ≠ m+1 by omega] using ok i (by omega)

/-- Common acyclic orientation is sufficient. -/
theorem aligned (o : Orders E) (ord : Strict A) (free : ∀ k, Free E A k)
    (f : V → Nat) (up : ∀ ⦃r x y⦄, E r x y → f x < f y) : Separated E A := by
  intro r x y edge prior
  obtain ⟨m,v,e,hx,hy,ok⟩ := sequence prior
  have w : HasWalk E A m := by
    refine ⟨r,v,e,?_,by rw [hx,hy]; exact edge,fun i l => (ok i l).2,
      fun i l => (ok i l).1,fun i l eq => ord.irr r (eq ▸ (ok i l).1)⟩
    apply Nat.lt_of_not_ge; intro h
    rw [show m = 0 by omega,hx] at hy
    subst y; exact o.irr edge
  obtain ⟨b,_,⟨t,u,g,h⟩,small⟩ := w.shortest
  apply free (b+1) (r := t) (m := b) (v := u) (e := g) (Nat.le_refl _)
  refine ⟨h,h.simple o small,?_⟩
  intro i j lt le eq
  have back := (h.repeatBound o small (c := 0) (by unfold Gap; intros; omega) lt le eq).1
  have high := up back
  have grow : ∀ l, i ≤ l → l ≤ b → f (u i) ≤ f (u l) := by
    intro l
    induction l with
    | zero => intro a _; rw [show i=0 by omega]; omega
    | succ l ih =>
      intro a bl
      by_cases z : i=l+1
      · rw [z]; omega
      exact Nat.le_trans (ih (by omega) (by omega)) (Nat.le_of_lt (up (h.step l bl)))
  exact Nat.not_lt.mpr (grow (j+1) (by omega) le) high

theorem owner (o : Strict A) (safe : Separated E A)
    (e : E r x y) (u : E q x y) : r=q := by
  by_cases eq : r=q
  · exact eq
  rcases o.total _ _ eq with h|h
  · exact False.elim (safe u (.step .same h e))
  exact False.elim (safe e (.step .same h u))

theorem unit (D : Data E s ps vs) (e : NextEdge E r x y) :
    ix E s r y = ix E s r x + 1 := by
  have low := D.rise e.1
  have le : (select s (fun z => along E z (r,y))).length ≤
      ((r,x)::select s (fun z => along E z (r,x))).length := by
    apply List.Nodup.length_le_of_subset (sub.nodup D.nd)
    rintro ⟨t,z⟩ hz
    obtain ⟨mem,eq,ed⟩ := sel.mp hz
    change t=r at eq; subst t
    change E r z y at ed
    by_cases same : z=x
    · subst z; simp
    have back := (D.sys.total (D.sys.support ed).1 (D.sys.support e.1).1 same).resolve_right
      (fun h => e.2 ⟨z,h,ed⟩)
    exact List.mem_cons.mpr (.inr (sel.mpr ⟨mem,rfl,back⟩))
  change ix E s r y ≤ ix E s r x + 1 at le
  omega

end Bridge.Clean.Hop
