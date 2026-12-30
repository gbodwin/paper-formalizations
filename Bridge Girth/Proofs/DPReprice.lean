import DPPotential
set_option autoImplicit false
namespace Bridge.Clean.Distance
open scoped Classical
variable {V R : Type} {G H D : List (V × V)} {x y z a b : V} {i j k n p T : Nat}
  {l m u v w : List (V × V)} {e d q : V × V}
variable {C : Costs V}

variable {s : Scale R} {f g : V × V → R} {P : V → R}

def Offset (s : Scale R) (f g : V × V → R) (P : V → R) :=
  ∀ e, s.add (g e) (P e.2) = s.add (P e.1) (f e)

theorem Offset.sum (b : Offset s f g P) (u : DenseScale s) (p : Path G x y l) :
    s.add (cost s g l) (P y) = s.add (P x) (cost s f l) := by
  induction p with
  | nil => exact u.comm _ _
  | @step x y z l _ _ ih =>
    change s.add (s.add (g (x,y)) (cost s g l)) _ =
      s.add _ (s.add (f (x,y)) (cost s f l))
    rw [s.assoc,ih,← s.assoc,show s.add (g (x,y)) (P y) = s.add (P x) (f (x,y)) from
      b (x,y),s.assoc]

theorem Offset.restore (b : Offset s f g P) (u : DenseScale s)
    (a : Preserves (prices s g) G H D) : Preserves (prices s f) G H D := by
  intro d i l p
  obtain ⟨m,t,w⟩ := a d i l p
  have le := (s.postAdd (P d.2) _ _).mpr w
  rw [b.sum u t,b.sum u p] at le
  exact ⟨m,t,(s.preAdd _ _ _).mp le⟩

def Translations (s : Scale R) := ∀ a b, ∃ z, s.add z b = a

theorem normalize (u : DenseScale s) (d : Translations s)
    (a : Stable (prices s f) G) :
    ∃ g, (∀ e∈G, s.le s.zero (g e)) ∧ ∃ P, Offset s f g P := by
  obtain ⟨P,i⟩ := potential s u f a
  have pick : ∀ e : V × V, ∃ z, s.add z (P e.2) = s.add (P e.1) (f e) :=
    fun e => d _ _
  refine ⟨fun e => (pick e).choose,?_,P,fun e => (pick e).choose_spec⟩
  intro e b
  apply (s.postAdd (P e.2) _ _).mp
  rw [s.left,(pick e).choose_spec]
  exact i e b

theorem signedUniform (u : DenseScale s) (d : Translations s) (v : Uniform s (nonnegative s) n p k) :
    Uniform s (attained s) n p k := by
  intro G D f nd dd i j size dom
  obtain ⟨B,a,r,t,b⟩ := prune (prices s f) G D
  obtain ⟨g,nn,P,o⟩ := normalize u d b.stable
  obtain ⟨H,e,w,q⟩ := v B D g (r.nodup nd) dd (fun _ h => i _ (r.subset h)) j size nn
  have z := o.restore u w
  refine ⟨H,e.trans r,?_,q⟩
  intro x m l y
  obtain ⟨_,c,k⟩ := t.preserves dom x m _ y
  obtain ⟨_,h,le⟩ := z x m _ c
  exact ⟨_,h,s.trans le k⟩

theorem domainsEqual (u : DenseScale s) (d : Translations s) :
    DP s (attained s) n p k ↔ DP s (nonnegative s) n p k := by
  have rev : ∀ j, Uniform s (attained s) n p j → Uniform s (nonnegative s) n p j :=
    fun _ v G D f a b c e g h => v G D f a b c e g ((stablePrices s f h).defined D)
  exact ⟨fun a => ⟨rev _ a.1, fun _ h => a.2 _ (signedUniform u d h)⟩,
    fun a => ⟨signedUniform u d a.1,fun _ h => a.2 _ (rev _ h)⟩⟩

theorem attainedBefore49 {h : Nat} (u : DenseScale s) (d : Translations s)
    (g : ExactBound s n p h) (dp : DP s (attained s) n p k) (hn : 2≤n) :
    k ≤ 3*(p*h) := before49 u g ((domainsEqual u d).mp dp) hn

end Bridge.Clean.Distance
