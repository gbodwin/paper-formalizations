import DPDistance
set_option autoImplicit false
namespace Bridge.Clean.Distance
open scoped Classical
variable {V R : Type} {G H D : List (V × V)} {x y z a b : V} {i j k n p T : Nat}
  {l m u v w : List (V × V)} {e d q : V × V}
variable {C : Costs V}

abbrev Arcs := List (Nat × Nat)
abbrev Domain (R : Type) := (Nat × Nat → R) → Arcs → Arcs → Prop

def attained (s : Scale R) : Domain R := fun f G D => Defined (prices s f) G D
def nonnegative (s : Scale R) : Domain R := fun f G _ => ∀ e∈G, s.le s.zero (f e)
def signed (R : Type) : Domain R := fun _ _ _ => True

def Uniform (s : Scale R) (U : Domain R) (n p k : Nat) :=
  ∀ (G D : Arcs) (f : Nat × Nat → R), G.Nodup → D.Nodup →
    Within G (List.range n) → Within D (List.range n) → D.length=p →
    U f G D → ∃ H, H.Sublist G ∧ Preserves (prices s f) G H D ∧ H.length ≤ k

def DP (s : Scale R) (U : Domain R) (n p k : Nat) :=
  Uniform s U n p k ∧ ∀ j, Uniform s U n p j → k ≤ j

theorem modePair (o : Bool) : ∃ A : Nat × Nat → Nat × Nat → Prop, Mode o A := by
  cases o
  · exact ⟨All,rfl⟩
  have a : Strict (fun x y : Nat => x<y) :=
    ⟨Nat.lt_irrefl,fun _ _ _ => Nat.lt_trans,fun _ _ => Nat.lt_or_gt_of_ne⟩
  exact ⟨_,a.lift⟩

variable {s : Scale R} {U : Domain R} {o : Bool}

theorem uniformUpper (a : ∀ f G D, U f G D → attained s f G D)
    (max : Maximum o n p 2 T) : Uniform s U n p (T-p) := by
  intro G D f i j r t size dom
  obtain ⟨A,b⟩ := modePair o
  obtain ⟨H,g,w,le⟩ := bound (prices s f) i j List.nodup_range r t b
    (T:=T) (by simpa only [List.length_range,size] using max)
  exact ⟨H,g,w.preserves (a _ _ _ dom),by omega⟩

theorem dpExists (a : ∀ f G D, U f G D → attained s f G D)
    (n p : Nat) (hn : 0<n) : ∃ k, DP s U n p k := by
  obtain ⟨T,_,m⟩ := maximumExists false n p 2 hn
  exact leastSize _ (T-p) (uniformUpper a m)

theorem dpUpper (a : ∀ f G D, U f G D → attained s f G D)
    (dp : DP s U n p k) (max : Maximum o n p 2 T) (hn : 0<n) :
    k+p ≤ T := by
  have i := max.2 _ (seed o n p 2 hn)
  have j := dp.2 _ (uniformUpper a max)
  omega

theorem lemma34 (dp : DP s (attained s) n p k) (max : Maximum false n p 2 T)
    (hn : 0<n) : k+p ≤ T := dpUpper (fun _ _ _ h => h) dp max hn

theorem theorem32Upper (dp : DP s (attained s) n p k) (max : Maximum false n p 2 T)
    (hn : 0<n) : k ≤ T := Nat.le_trans (Nat.le_add_right _ _) (lemma34 dp max hn)

theorem theorem4Upper (dp : DP s (attained s) n p k) (max : Maximum true n p 2 T)
    (hn : 0<n) : k+p ≤ T := dpUpper (fun _ _ _ h => h) dp max hn

theorem ordinary (dp : DP s (nonnegative s) n p k) (max : Maximum o n p 2 T)
    (hn : 0<n) : k+p ≤ T :=
  dpUpper (fun f _ D h => (stablePrices s f h).defined D) dp max hn

theorem ordinaryExists (s : Scale R) (n p : Nat) (hn : 0<n) :
    ∃ k, DP s (nonnegative s) n p k :=
  dpExists (fun f _ D h => (stablePrices s f h).defined D) n p hn

end Bridge.Clean.Distance
