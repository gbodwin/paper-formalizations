import StrongHypothesis
set_option autoImplicit false
namespace Bridge.Clean.Strong
open H30
variable {P V X : Type} {E : Edge P V} {s : Rows P V} {A : P → P → Prop}
    {vs : List V} {ps : List P} {rank : V → Nat} {n m C : Nat}

structure Placement (l : List X) (A : X → X → Prop) (f : X → Nat) (g : Nat → X) : Prop where
  fits : ∀ x ∈ l, f x < l.length
  inv : ∀ x ∈ l, g (f x) = x
  reflects : ∀ x ∈ l, ∀ y ∈ l, f x < f y → A x y

theorem place {l : List X} (p : 0<l.length) (R : X → X → Prop)
    (ir : ∀ x, ¬R x x)
    (tr : ∀ x y z, R x y → R y z → R x z)
    (lin : ∀ x ∈ l, ∀ y ∈ l, x≠y → R x y ∨ R y x) :
    ∃ f g, Placement l R f g := by
  classical
  let f := fun x => count l (fun z => R z x)
  have lt : ∀ x ∈ l, ∀ y, R x y → f x < f y := by
    intro x hx y h
    exact strict (fun _ _ a => tr _ _ _ a h) hx (ir _) h
  have eq : ∀ x ∈ l, ∀ y ∈ l, f x = f y → x=y := by
    intro x a y b e
    by_cases k : x=y
    · exact k
    rcases lin x a y b k with i|i
    · exact False.elim ((Nat.ne_of_lt (lt _ a _ i)) e)
    exact False.elim ((Nat.ne_of_gt (lt _ b _ i)) e)
  obtain ⟨x₀,_⟩ := List.exists_mem_of_ne_nil _ (List.length_pos_iff.mp p)
  let g := fun j => if h : ∃ x ∈ l, f x=j then Classical.choose h else x₀
  refine ⟨f,g,?_,?_,?_⟩
  · intro x h
    exact List.length_filter_lt_length_iff_exists.mpr ⟨x,h,by simpa using ir x⟩
  · intro x h
    have z : ∃ y ∈ l, f y=f x := ⟨x,h,rfl⟩
    simp only [g,dite_eq_left z]
    exact eq _ (Classical.choose_spec z).1 _ h (Classical.choose_spec z).2
  intro x a y b u
  have ne : x≠y := by rintro rfl;omega
  exact (lin _ a _ b ne).resolve_right (fun h => Nat.lt_asymm u (lt _ b _ h))

theorem leftPlace (p : 0<vs.length) (rank : V → Nat) :
    ∃ (f : V → Nat) (g : Nat → V), (∀ x ∈ vs, f x < vs.length) ∧ (∀ x ∈ vs, g (f x) = x) ∧
      (∀ x ∈ vs, ∀ y ∈ vs, f x < f y → rank x ≤ rank y) := by
  obtain ⟨j,inj⟩ := ranking vs
  let R := fun x y => rank x < rank y ∨ (rank x=rank y ∧ j x < j y)
  obtain ⟨f,g,z⟩ := place p R (by unfold R;intros;omega)
    (by unfold R;intros;omega) (by
      intro x a y b ne
      have : j x ≠ j y := fun e => ne (inj _ a _ b e)
      unfold R;omega)
  refine ⟨f,g,z.fits,z.inv,?_⟩
  intro x a y b u
  have := z.reflects _ a _ b u
  unfold R at this;omega

/-- Fixed ordering of C₂ₖ, k=m+1. The two classes are intervals. -/
def Cycle (G : Graph) (m : Nat) :=
  ∃ x y : Nat → Nat, (x m,y m)∈G ∧ (x 0,y m)∈G ∧
    x m < y 0 ∧ ∀ i, i<m → x i < x (i+1) ∧ y i < y (i+1) ∧
      (x i,y i)∈G ∧ (x (i+1),y i)∈G

def OrderedBound (n m C : Nat) := ∀ G, Simple (2*n) G → ¬ Cycle G m → G.length ≤ C

theorem orderedReduction (d : Data E s ps vs) (o : Strict A) (sep : Hop.Separated E A)
    (up : ∀ ⦃q x y⦄, E q x y → rank x < rank y)
    (l : vs.length=n) (r : ps.length=n) (hn : 0<n) (hm : 0<m) :
    ∃ G, Simple (2*n) G ∧ (¬ Cycle G m) ∧ G.length = s.length := by
  obtain ⟨a,b,fits,inv,refl'⟩ := leftPlace (show 0<vs.length by omega) rank
  obtain ⟨c,e,u⟩ := place (show 0<ps.length by omega) A o.irr o.trans
    (fun x _ y _ => o.total x y)
  let F := fun z : P × V => (a z.2,n+c z.1)
  let G := s.map F
  have edge : ∀ x y, (x,y)∈G → inc s (e (y-n)) (b x) ∧ b x∈vs ∧
      e (y-n)∈ps ∧ a (b x)=x ∧ n+c (e (y-n))=y := by
    intro x y h
    obtain ⟨⟨q,v⟩,i,t⟩ := List.mem_map.mp h
    have hq : q∈ps := d.row _ i
    have hv : v∈vs := d.col _ i
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj t
    simp only [Nat.add_sub_cancel_left,u.inv _ hq,inv _ hv]
    exact ⟨i,hv,hq,True.intro,True.intro⟩
  refine ⟨G,⟨mapDistinct d.nd ?_,?_⟩,?_,List.length_map _⟩
  · intro x i y j eq
    obtain ⟨p,q⟩ := Prod.mk.inj eq
    apply Prod.ext
    · rw [← u.inv _ (d.row _ i),← u.inv _ (d.row _ j),Nat.add_left_cancel q]
    rw [← inv _ (d.col _ i),← inv _ (d.col _ j),p]
  · intro z i
    obtain ⟨q,h,rfl⟩ := List.mem_map.mp i
    have := fits _ (d.col q h)
    have := u.fits _ (d.row q h)
    unfold F;dsimp;omega
  rintro ⟨x,y,last,first,_,step⟩
  have lift : ∀ i j k, x i < x j → (x i,y k)∈G → (x j,y k)∈G →
      E (e (y k-n)) (b (x i)) (b (x j)) := by
    intro i j k lt h t
    obtain ⟨p,v,_,a₁,_⟩ := edge _ _ h
    obtain ⟨q,w,_,a₂,_⟩ := edge _ _ t
    have less : a (b (x i)) < a (b (x j)) := by omega
    have ne : b (x i) ≠ b (x j) := fun h => Nat.ne_of_lt less (congrArg a h)
    exact (d.sys.total p q ne).resolve_right (fun bad =>
      Nat.not_lt_of_ge (refl' _ v _ w less) (up bad))
  have z : ∀ i, i ≤ m → Hop.Prior E A (e (y m-n)) (b (x 0)) (b (x i)) ∧ x 0 ≤ x i := by
    intro i
    induction i with
    | zero => exact fun _ => ⟨.same,Nat.le_refl _⟩
    | succ i ih =>
      intro hi
      obtain ⟨z,u'⟩ := ih (by omega)
      obtain ⟨lt,_,p,q⟩ := step i hi
      have lt' : y i < y m := by
        suffices t : ∀ j, i < j → j ≤ m → y i < y j from t m hi (Nat.le_refl _)
        intro j
        induction j with
        | zero => omega
        | succ j ih =>
          intro g h
          have v := (step j h).2.1
          by_cases eq : i=j
          · subst j;exact v
          exact Nat.lt_trans (ih (by omega) (by omega)) v
      obtain ⟨_,_,p',_,a₁⟩ := edge _ _ p
      obtain ⟨_,_,q',_,a₂⟩ := edge _ _ last
      have earlier := u.reflects _ p' _ q' (by omega)
      exact ⟨.step z earlier (lift _ _ _ lt p q),by omega⟩
  have t := (step (m-1) (by omega)).1
  rw [show m-1+1=m by omega] at t
  exact sep (lift 0 m m (Nat.lt_of_le_of_lt (z (m-1) (by omega)).2 t) first last)
    (z m (Nat.le_refl _)).1

theorem theorem31Ordered (hn : 0<n) (hm : 0<m) {T : Nat} (a : Admits n n T)
    (ext : OrderedBound n m C) : T ≤ 2*C := by
  obtain ⟨_,⟨_,_,_,_,_,_,_,d,o,_,⟨rank,up⟩,g,x,y,rfl⟩,_,b⟩ := corollary47 hn hn a
  have sep := Hop.aligned d.sys.orders o (Hop.uncap d (y.symm ▸ g)) rank up
  obtain ⟨G,s,f,l⟩ := orderedReduction d o sep (fun {_ _ _} h => up h) x y hn hm
  exact Nat.le_trans b (Nat.mul_le_mul_left _ (l ▸ ext _ s f))

end Bridge.Clean.Strong
