import Failing
set_option autoImplicit false
namespace Bridge.Clean.Hop.Core
open Time.Nest.Scale
variable {P V : Type} {s : Rows P V} {E : Edge P V} {A : P → P → Prop}
  {ps : List P} {vs : List V} {n p k T m d H : Nat} {r q a : P} {x y z u v w : V}
  {f : V → V} {l t b : List P} {c g h : List V}


variable {owner : P → V}

theorem progress (D : Data E s ps vs) (o : Strict A) (free : ∀ k, Free E A k)
    (link : Linked E f b owner) (cov : Covering f vs g)
    (fail : Bad E A b r) (early : ∀ q ∈ b, A q r) :
    ∃ f' d i U, Covering f' vs d ∧ Linked E f' (i++b) U ∧
      (∀ q ∈ i, A q r) ∧ d.length+i.length ≤ g.length ∧ d.length < g.length := by
  obtain ⟨x,y,e,a⟩ := fail
  obtain ⟨l,c,w,ok⟩ := toRoad f a
  obtain ⟨t,h,st,u,min⟩ := minimize w
  have off : ∀ q ∈ t, q ∉ b := fun q m => (ok q (st m)).1
  rcases foldOrSimple D.sys.orders u min with nd|fold
  · obtain ⟨j,path,n,m⟩ := expand link u nd (simpleRoad u min) off
    apply False.elim
    apply block (Time.law D o (free (j.length+2)) (by omega)) e.1 path n _ (by omega)
    intro q mq
    exact (m q mq).elim (fun z => (ok q (st z)).2) (fun z => early q z.1)
  obtain ⟨f',d,i,U,cov',link',sub',cost,lt⟩ := contract D link cov u off fold
  exact ⟨_,_,_,_,cov',link',fun q m => (ok q (st (sub' m))).2,cost,lt⟩

theorem settle (D : Data E s ps vs) (o : Strict A) (free : ∀ k, Free E A k)
    (link : Linked E f b owner) (cov : Covering f vs g)
    (early : ∀ r, Bad E A b r → ∀ q ∈ b, A q r)
    (budget : b.length+g.length ≤ vs.length) :
    ∃ t : List P, t.length ≤ vs.length-1 ∧ Separated (leftOver E t) A := by
  generalize hn : g.length=n
  induction n using Nat.strongRecOn generalizing g b f owner with
  | ind n ih =>
    by_cases safe : Separated (leftOver E b) A
    · refine ⟨b,?_,safe⟩
      by_cases z : vs=[]
      · rw [z,List.length_nil] at budget ⊢; omega
      obtain ⟨x,m⟩ := List.exists_mem_of_ne_nil _ z
      have := List.length_pos_of_mem (cov _ m)
      omega
    obtain ⟨r,h,first⟩ := earliest D o safe
    obtain ⟨f',d,i,U,cov',link',pr,cost,le⟩ := progress D o free link cov h (early r h)
    refine ih d.length (by omega) link' cov' ?_ (by rw [List.length_append]; omega) rfl
    intro u fail q m
    rcases List.mem_append.mp m with m|m
    · rcases first u (earlierBad fail) with rfl|e
      · exact pr q m
      exact o.trans _ _ _ (pr q m) e
    exact early _ (earlierBad fail) _ m

theorem retire (D : Data E s ps vs) (o : Strict A) (free : ∀ k, Free E A k) :
    ∃ t : List P, t.length ≤ vs.length-1 ∧ Separated (leftOver E t) A := by
  by_cases z : vs=[]
  · refine ⟨[],Nat.zero_le _,?_⟩
    intro r x y e _
    have a := D.col _ (D.sys.support e.1).1
    rw [z] at a; contradiction
  obtain ⟨x,_⟩ := List.exists_mem_of_ne_nil _ z
  apply settle D o free (f := id) (b := []) (owner := fun _ => x) (g := vs)
  · intro u v e; change u=v at e; subst v
    exact ⟨[],.nil,by simp,by simp⟩
  · exact fun _ h => h
  · simp
  simp

end Bridge.Clean.Hop.Core
