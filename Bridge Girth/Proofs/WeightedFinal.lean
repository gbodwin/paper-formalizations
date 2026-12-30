import WeightedRows
set_option autoImplicit false
namespace Bridge.Clean.Distance.Oracle36
open scoped Classical
open Online Offline Offline.Oracle

variable {R : Type} {s : Scale R} {f : Pair → R} {G H A D l m : Arcs} {C : Costs Nat}
  {d e : Pair} {x y z n p b k : Nat} {r t : Pair → Arcs}
variable {o : Pair → Pair} {S : Arcs}


theorem distinguish (bound : Exact36 s n p b) (g : G.Nodup) (v : Within G (List.range n))
    (j : D.Nodup) (y : Within D (List.range n)) (len : D.length=p) (incl : A⊆D)
    (pos : Positive (prices s f) G) (a : Assigned (prices s f) G A o)
    (h : Independent (prices s f) G A) : (bits G o).length≤b := by
  obtain ⟨read,ok⟩ := bound
  apply counting (sub.nodup g) (fun w e => SeenTail e (read w (o e)))
  intro S _
  let B := fun d => (start pos a h S d).choose
  obtain ⟨H,F,c,nd,within,_⟩ := encodeAll B pos g v
  have pp := c.positive pos s f rfl
  obtain ⟨w,t,query⟩ := ok H D (bill s f F) nd j within y len (pp.stable.defined D)
  refine ⟨w,t,?_⟩
  intro e m
  have i := (a e (sel.mp m).1).1
  have eq : newPair B (o e)=o e :=
    Prod.ext ((start pos a h S (o e)).choose_spec i) rfl
  have u := c.unique pos (o e)
  rw [eq] at u
  have z := query _ (incl i)
  have ans : read w (o e)=some (letters B (o e)) := by
    cases r : read w (o e) with
    | none =>
      rw [r] at z
      exact False.elim (z ⟨_,u.1.1⟩)
    | some l =>
      rw [r] at z
      exact congrArg some (u.2 _ z.1)
  change e∈S ↔ SeenTail e (read w (o e))
  rw [ans]
  exact decodeBit pos a h B m

theorem forget (u : DenseScale s) (bound : Exact36 s n p b) : Oracle.Bound n p b := by
  obtain ⟨v,i⟩ := u.unit
  obtain ⟨read,h⟩ := bound
  refine ⟨read,?_⟩
  intro G D a j g z l
  obtain ⟨w,m,q⟩ := h G D (fun _ => v) a j g z l ((unitPos u i G).stable.defined D)
  refine ⟨w,m,?_⟩
  intro d k
  have t := q d k
  cases e : read w d with
  | none => rw [e] at t;exact t
  | some l => rw [e] at t;exact t.1.1

theorem lower36 (u : DenseScale s) (tr : Translations s) (hn : 2≤n) (fit : p≤n*n)
    (dp : DP s (attained s) n p k) (bound : Exact36 s n p b) : k≤10*b := by
  obtain ⟨G,A,f,g,j,v,y,l,len,pos,h,hard⟩ := lemma33 u tr dp
  obtain ⟨o,a⟩ := hard.assign pos
  obtain ⟨D,r,t,z,i⟩ := pad j y l fit
  have bitsBound := distinguish bound g v t z i r pos a h
  have total := capacity pos a g
  have smallBound := Oracle.small hn fit (forget u bound)
  omega

def Minimum36 (s : Scale R) (n p b : Nat) :=
  Exact36 s n p b ∧ ∀ j, Exact36 s n p j → b≤j

theorem theorem36 (u : DenseScale s) (tr : Translations s) (hn : 2≤n) (hp : 0<p)
    (fit : p≤n*n) (dp : DP s (attained s) n p k) :
    ∃ b, Minimum36 s n p b ∧ k≤10*b ∧ b≤20*(n.log2+1)*k := by
  have upper := upper36 u hn hp fit dp
  obtain ⟨b,v,m⟩ := leastSize (Exact36 s n p) _ upper
  exact ⟨b,⟨v,m⟩,lower36 u tr hn fit dp v,Nat.le_trans (m _ upper) (budget hn)⟩
end Bridge.Clean.Distance.Oracle36
