import DPExact
set_option autoImplicit false
namespace Bridge.Clean.Distance
open scoped Classical
variable {V R : Type} {G H D : List (V × V)} {x y z a b : V} {i j k n p T : Nat}
  {l m u v w : List (V × V)} {e d q : V × V}
variable {C : Costs V}

variable {s : Scale R} {f g : V × V → R} {S : List (V × V)} {c : R} {h : Nat}

theorem Path.aug (w : Path G x y l) (s : Scale R) (f g : V × V → R) (S : List (V × V)) :
    Aug s G S f g x y (cost s f l) l.length := by
  induction w with
  | nil => exact .nil _
  | step i _ ih => exact .step (.inl ⟨i,rfl⟩) ih

def AugMin (s : Scale R) (G S : List (V × V)) (f g : V × V → R) (x y : V) (c : R) (k : Nat) :=
  Aug s G S f g x y c k ∧ ∀ r j, Aug s G S f g x y r j → s.le c r

theorem AugMin.equiv (a : Correct s G S f g) :
    AugMin s G S f g x y c k ↔
      Aug s G S f g x y c k ∧ ∃ m, Min (prices s f) G x y m ∧ c=cost s f m := by
  constructor
  · rintro ⟨t,r⟩
    obtain ⟨m,p,e⟩ := t.expand a
    exact ⟨t,m,⟨p.walk,fun l i => by
      change s.le (cost s f m) (cost s f l)
      rw [e]
      exact r _ _ (i.aug s f g S)⟩,e.symm⟩
  rintro ⟨t,m,p,rfl⟩
  refine ⟨t,fun r _ w => ?_⟩
  obtain ⟨l,j,rfl⟩ := w.expand a
  exact p.2 _ j.walk

/-- The size-equality convention, with the usual restriction to reachable pairs. -/
def PaperHopBound (s : Scale R) (n p h : Nat) :=
  ∀ (G : Arcs) (f : Nat × Nat → R), G.Nodup → Within G (List.range n) →
    Positive (prices s f) G →
      ∃ S g, S.Nodup ∧ Within S (List.range n) ∧ S.length = p ∧ Correct s G S f g ∧
      ∀ x∈List.range n, ∀ y∈List.range n, (∃ l, Path G x y l) →
        ∃ c k, k≤h ∧ AugMin s G S f g x y c k

theorem PaperHopBound.relax (b : PaperHopBound s n p h) : Definition20 s n p h := by
  intro G f i j pos
  obtain ⟨S,g,_,_,t,a,r⟩ := b G f i j pos
  refine ⟨S,g,Nat.le_of_eq t,a,?_⟩
  intro x e y w z
  obtain ⟨c,k,q,u⟩ := r x e y w z
  obtain ⟨v,l,p,rfl⟩ := (AugMin.equiv a).mp u
  exact ⟨l,k,q,p,v⟩

theorem paperConsequence (u : DenseScale s) (d : Translations s)
    (b : PaperHopBound s n p h) (dp : DP s (attained s) n p k) (hn : 2≤n) :
    k ≤ 3*(p*h) := attainedBefore49 u d b.relax.exact dp hn

end Bridge.Clean.Distance
