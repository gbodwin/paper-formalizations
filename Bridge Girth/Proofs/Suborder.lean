import Tails
set_option autoImplicit false
namespace Bridge.Clean.Hop
open Dye
variable {P V : Type} {s : Rows P V} {E : Edge P V} {A : P → P → Prop}
  {ps : List P} {vs : List V} {n p k T m L H i j c : Nat} {r q a : P} {x y z : V}

variable {f : V → Nat}
def Increasing (E : Edge P V) (f : V → Nat) (r : P) (l : List V) :=
  ∀ ⦃x y⦄, x ∈ l → y ∈ l → E r x y → f x < f y

def pool (E : Edge P V) (s : Rows P V) (f : V → Nat) (r : P) (l : List V) :=
  l.Nodup ∧ (∀ x ∈ l, inc s r x) ∧ Increasing E f r l

theorem maximal (D : Data E s ps vs) (f : V → Nat) (r : P) :
    ∃ l, pool E s f r l ∧ ∀ t, pool E s f r t → t.length ≤ l.length := by
  let good := fun k => ∃ t, pool E s f r t ∧ t.length=k
  obtain ⟨k,⟨l,hl,eq⟩,_,mx⟩ := boundedMax good vs.length
    ⟨0,⟨[],⟨by simp,by simp,by simp [Increasing]⟩,rfl⟩,Nat.zero_le _⟩
  refine ⟨l,hl,fun t a => ?_⟩
  rw [eq]
  exact mx _ ⟨t,a,rfl⟩ (a.1.length_le_of_subset (fun _ m => D.col _ (a.2.1 _ m)))

def ascending (E : Edge P V) (f : V → Nat) (r : P) (x y : V) :=
  E r x y ∧ f x < f y

theorem build (D : Data E s ps vs) (mx : inc s r x) (w : stair (ascending E f r) k x) :
    ∃ t, pool E s f r t ∧ t.length = k+1 ∧ ∀ z ∈ t, z=x ∨ ascending E f r z x := by
  induction k generalizing x with
  | zero =>
    refine ⟨[x],⟨by simp,by simpa,?_⟩,rfl,by simp⟩
    intro a b ha hb e
    simp at ha hb; subst a; subst b; exact False.elim (D.sys.irr e)
  | succ k ih =>
    obtain ⟨y,e,g⟩ := w
    obtain ⟨t,⟨nd,mem,ok⟩,len,top⟩ := ih (D.sys.support e.1).1 g
    have lt : ∀ z ∈ t, ascending E f r z x := by
      intro z m
      rcases top z m with rfl|a
      · exact e
      exact ⟨D.sys.trans a.1 e.1,Nat.lt_trans a.2 e.2⟩
    have no : x ∉ t := fun m => D.sys.irr (lt x m).1
    refine ⟨x::t,⟨List.nodup_cons.mpr ⟨no,nd⟩,?_,?_⟩,by simp [len],?_⟩
    · intro a h
      rcases List.mem_cons.mp h with rfl|h
      · exact mx
      exact mem _ h
    · intro a b ha hb ed
      rcases List.mem_cons.mp ha with rfl|aa <;> rcases List.mem_cons.mp hb with rfl|bb
      · exact False.elim (D.sys.irr ed)
      · exact False.elim (D.sys.irr (D.sys.trans ed (lt b bb).1))
      · exact (lt a aa).2
      exact ok aa bb ed
    exact fun z m => (List.mem_cons.mp m).imp_right (lt z)

theorem pack (D : Data E s ps vs) (o : Strict A) (free : ∀ k, Free E A k)
    (eh : EH vs.length p H) (f : V → Nat) :
    ∃ M : P → Nat, total ps M ≤ (H+1)*(p+ps.length) ∧
      (∀ r t, pool E s f r t → t.length ≤ M r) ∧
      ∀ r x, inc s r x → ¬ stair (ascending E f r) (M r) x := by
  let l := fun r => Classical.choose (maximal D f r)
  have ok : ∀ r, pool E s f r (l r) ∧ ∀ t, pool E s f r t → t.length ≤ (l r).length :=
    fun r => Classical.choose_spec (maximal D f r)
  let t := select s (fun z => z.2 ∈ l z.1)
  have sub' : t.Sublist s := sub
  have dt := D.subsetRows sub'
  have safe := aligned dt.sys.orders o (fun k => (free k).restrictTo (inc t))
    f (fun r _ _ e => (ok r).1.2.2 (sel.mp e.2.1).2 (sel.mp e.2.2).2 e.1)
  refine ⟨fun r => (l r).length,?_,fun r => (ok r).2,?_⟩
  · have cap := weighted dt o safe eh
    rw [← Time.Nest.totalMass dt.labels dt.row] at cap
    apply Nat.le_trans _ cap
    apply mon
    intro r _
    apply cardMap (f := Prod.mk r) (ok r).1.1
    · exact fun x m => sel.mpr ⟨sel.mpr ⟨(ok r).1.2.1 x m,m⟩,rfl⟩
    exact fun _ _ _ _ eq => (Prod.mk.inj eq).2
  intro r x mx h
  obtain ⟨u,b,le,_⟩ := build D mx h
  change u.length = (l r).length+1 at le
  have := (ok r).2 u b
  omega

end Bridge.Clean.Hop
