import DPReprice
set_option autoImplicit false
namespace Bridge.Clean.Distance
open scoped Classical
variable {V R : Type} {G H D : List (V × V)} {x y z a b : V} {i j k n p T : Nat}
  {l m u v w : List (V × V)} {e d q : V × V}
variable {C : Costs V}

variable {s : Scale R} {f g : V × V → R} {S : List (V × V)} {c : R} {h : Nat}

/-- A walk with explicit scalar cost and hop count in the weighted augmentation. -/
inductive Aug (s : Scale R) (G S : List (V × V)) (f g : V × V → R) :
    V → V → R → Nat → Prop
| nil (x : V) : Aug s G S f g x x s.zero 0
| step {x y z : V} {c r : R} {k : Nat} :
    ((x,y)∈G ∧ r=f (x,y) ∨ (x,y)∈S ∧ r=g (x,y)) →
    Aug s G S f g y z c k → Aug s G S f g x z (s.add r c) (k+1)

def Correct (s : Scale R) (G S : List (V × V)) (f g : V × V → R) :=
  ∀ e∈S, ∃ l, Min (prices s f) G e.1 e.2 l ∧ g e = cost s f l

theorem Aug.expand (w : Aug s G S f g x y c k) (a : Correct s G S f g) :
    ∃ m, Route (prices s f) G S x y m k ∧ cost s f m=c := by
  induction w with
  | nil => exact ⟨[],.halt _,rfl⟩
  | @step x y z c r k b _ ih =>
    obtain ⟨m,t,rfl⟩ := ih
    rcases b with ⟨i,rfl⟩|⟨i,rfl⟩
    · exact ⟨_,.arc i t,rfl⟩
    obtain ⟨l,p,j⟩ := a _ i
    exact ⟨_,.jump i p t,by rw [costJoin,j]⟩

/-- Only reachable pairs need a shortest route. An exact size promise implies
this at-most size promise. We only test positive graphs. -/
def Definition20 (s : Scale R) (n p h : Nat) :=
  ∀ (G : Arcs) (f : Nat × Nat → R), G.Nodup → Within G (List.range n) →
    Positive (prices s f) G →
      ∃ S g, S.length ≤ p ∧ Correct s G S f g ∧
      ∀ x∈List.range n, ∀ y∈List.range n, (∃ l, Path G x y l) →
        ∃ m k, k≤h ∧ Min (prices s f) G x y m ∧ Aug s G S f g x y (cost s f m) k

theorem Path.ends {vs : List V} (a : Within G vs) (w : Path G x y l) :
    x=y ∨ (x∈vs ∧ y∈vs) := by
  induction w with
  | nil => exact .inl rfl
  | step e _ ih =>
    refine .inr ⟨(a _ e).1,?_⟩
    rcases ih with rfl|i
    · exact (a _ e).2
    exact i.2

theorem Definition20.exact (b : Definition20 s n p h) : ExactBound s n p h := by
  intro G f i j pos
  obtain ⟨S,g,t,a,y⟩ := b G f i j pos
  refine ⟨S,t,?_⟩
  intro x z l w
  rcases w.ends j with rfl|⟨m,v⟩
  · exact ⟨[],0,⟨.nil _,fun _ r => pos.stable r⟩,.halt _,Nat.zero_le _⟩
  obtain ⟨u,k,r,c,q⟩ := y x m z v ⟨l,w⟩
  obtain ⟨e,o,d⟩ := q.expand a
  refine ⟨e,k,⟨o.walk,?_⟩,o,r⟩
  intro l p
  change s.le (cost s f e) (cost s f l)
  rw [d]
  exact c.2 _ p

theorem firstInequality (u : DenseScale s) (d : Translations s) (b : Definition20 s n p h)
    (dp : DP s (attained s) n p k) : k ≤ 2*(p*h)+p :=
  dpFromEH u b.exact ((domainsEqual u d).mp dp)

/-- Reduction only. The lower comparison with DP in Lemma 35 is a genuine gap. -/
theorem reduce49 (u : DenseScale s) (d : Translations s) (b : Definition20 s n p h)
    (hn : 2≤n) (dp : DP s (attained s) n p k)
    (lemma35 : T ≤ i*k) : T ≤ (i*3)*(p*h) := by
  rw [Nat.mul_assoc]
  exact Nat.le_trans lemma35 (Nat.mul_le_mul_left _ (attainedBefore49 u d b.exact dp hn))

end Bridge.Clean.Distance
