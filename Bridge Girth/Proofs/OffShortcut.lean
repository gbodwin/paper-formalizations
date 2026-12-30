import OffCanonical
set_option autoImplicit false
namespace Bridge.Clean.Offline
open Hop Hop.Core Distance Distance.Online
open scoped Classical
variable {P V Q W : Type} {E : Edge P V} {F : Edge Q W} {A : P → P → Prop}
  {s : Rows P V} {ps : List P} {vs : List V} {n p T k : Nat}

open Dye
variable {G : V → V → Prop} {S : List (V × V)} {r q : P} {x y z : V} {h m l : Nat}

def aug (G : V → V → Prop) (S : List (V × V)) (x y : V) :=
  G x y ∨ (x,y) ∈ S ∧ ∃ m, Travel G x y m

/-- Necessary condition on any universal bound. Only reachable pairs
are tested. Ineligible shortcuts in S are ignored. -/
def Shortcut (n p h : Nat) :=
  ∀ (V : Type) (vs : List V) (G : V → V → Prop), vs.Nodup → vs.length=n →
    (∀ ⦃x y⦄, G x y → x∈vs ∧ y∈vs ∧ x≠y) →
    ∃ S : List (V × V), S.length≤p ∧ ∀ ⦃x y m⦄, Travel G x y m →
      ∃ l, l≤h ∧ Travel (aug G S) x y l

theorem expand (a : Travel (aug G S) x y m) : ∃ l, Travel G x y l := by
  induction a with
  | nil => exact ⟨_,.nil _⟩
  | step e _ ih =>
    obtain ⟨_,t⟩ := ih
    rcases e with i|⟨_,_,u⟩
    · exact ⟨_,.step i t⟩
    exact ⟨_,u.join t⟩

theorem tailOnRow (d : Data E s ps vs) (u : Absolute E) (g : DAG E)
    (i : inc s r x) (j : inc s r z) (a : Travel (unionNet E) x y m)
    (b : Travel (unionNet E) y z l) : x=y ∨ E r x y := by
  induction a with
  | nil => exact .inl rfl
  | step e w ih =>
    obtain ⟨q,h⟩ := e
    have eq := canonical d u g i j h.1 ((w.join b).lift (fun _ _ a => by
      obtain ⟨t,t'⟩ := a
      exact ⟨t,t'.1⟩))
    subst q
    rcases ih (d.sys.support h.1).2 b with eq|b'
    · subst_vars;exact .inr h.1
    exact .inr (d.sys.trans h.1 b')

theorem interval (d : Data E s ps vs) (u : Absolute E) (g : DAG E)
    (i : inc s r x) (j : inc s r z) (a : Travel (aug (unionNet E) S) x z m) :
    ix E s r z ≤ ix E s r x + m ∨ Skip E s S r (ix E s r x) (ix E s r z) := by
  induction a with
  | nil => exact .inl (Nat.le_refl _)
  | @step x y z m e w ih =>
    obtain ⟨l,b⟩ := expand w
    rcases e with ⟨q,h⟩|⟨t,_,a⟩
    · have eq := canonical d u g i j h.1 (b.lift (fun _ _ a => by
        obtain ⟨t,t'⟩ := a
        exact ⟨t,t'.1⟩))
      subst q
      have step := Hop.unit d h
      rcases ih (d.sys.support h.1).2 j with le|⟨v,hit,lo,hi⟩
      · exact .inl (by omega)
      exact .inr ⟨_,hit,by omega,hi⟩
    rcases tailOnRow d u g i j a b with eq|r'
    · subst y; exact (ih i j).imp_left (by omega)
    have le := (fixed d u g (d.sys.support r').2 j b).2
    have lt := d.rise r'
    exact .inr ⟨x,⟨y,t,r'⟩,Nat.le_refl _,by omega⟩

theorem countShortcuts (d : Data E s ps vs) (u : Absolute E) (g : DAG E)
    (o : Strict A) (test : Shortcut vs.length p h) :
    s.length ≤ (h+1)*(p+ps.length) := by
  have legal : ∀ ⦃x y⦄, unionNet E x y → x∈vs ∧ y∈vs ∧ x≠y := by
    rintro x y ⟨q,e,_⟩
    obtain ⟨i,j⟩ := d.sys.support e
    exact ⟨d.col _ i,d.col _ j,fun eq => d.sys.irr (eq ▸ e)⟩
  obtain ⟨S,b,hit⟩ := test _ _ _ d.vertices rfl legal
  have C : Hop.Cover E s S h := by
    intro r x y e
    obtain ⟨_,a⟩ := segment d e
    obtain ⟨_,l,k'⟩ := hit a
    exact (interval d u g (d.sys.support e).1 (d.sys.support e).2 k').imp_left (by omega)
  have a := mon (s := ps) (fun r _ => localCount d C r)
  rw [Time.Nest.totalMass d.labels d.row,scale,add,Dye.const,Nat.mul_one,
    Time.Nest.totalMass (l := marks E s S) d.labels (fun z m => d.row z (sel.mp m).1)] at a
  exact Nat.le_trans a (Nat.mul_le_mul_left _ (Nat.add_le_add_right
    (Nat.le_trans (Hop.charge d o (order o u)) b) _))

theorem positive (hn : 2≤n) (test : Shortcut n p h) : 0<h := by
  let G := fun x y : Nat => x=0 ∧ y=1
  have ok : ∀ ⦃x y⦄, G x y → x∈List.range n ∧ y∈List.range n ∧ x≠y := by
    simp only [List.mem_range,G];intros;omega
  obtain ⟨_,_,t⟩ := test _ _ _ List.nodup_range List.length_range ok
  obtain ⟨m,l,b⟩ := t (.step (show G 0 1 from ⟨rfl,rfl⟩) (.nil _))
  cases b
  omega

theorem theorem48 (hn : 2≤n) (hp : 0<p) (test : Shortcut n p h) (a : Admits n p T) :
    T≤8*(h*p) := by
  have ph := positive hn test
  have := Nat.mul_le_mul_right p ph
  rw [Nat.one_mul] at this
  obtain ⟨_,⟨_,_,_,_,_,_,_,d,o,_,g,free,rfl,rfl,rfl⟩,_,le⟩ :=
    corollary42 (by omega : 0<n) hp a
  have e := countShortcuts d (Strong.Compare.dagAbsolute d free g) g o test
  rw [← Nat.two_mul,Nat.add_mul,Nat.one_mul,Nat.mul_left_comm] at e
  omega
end Bridge.Clean.Offline
