import StretchReplay
set_option autoImplicit false
namespace Bridge.Clean.Stretch
open Hop Hop.Core Distance Distance.Online
open scoped Classical
variable {n p a b j k m T K U B : Nat} {G H D l w : Arcs} {f g : Nat × Nat → Nat}
  {P : Type} {E : Edge P Nat} {A : P → P → Prop} {s : Rows P Nat} {ps rs : List P}

def Dist (G : Arcs) (f : Nat × Nat → Nat) (d : Nat × Nat) (i : Nat) :=
  (∃ l, Path G d.1 d.2 l ∧ fare f l = i) ∧ ∀ l, Path G d.1 d.2 l → i ≤ fare f l

theorem best {d : Nat × Nat} (q : Path G d.1 d.2 w) : ∃ i, Dist G f d i := by
  obtain ⟨i,h,j⟩ := leastSize (fun i => ∃ l, Path G d.1 d.2 l ∧ fare f l = i)
    (fare f w) ⟨w,q,rfl⟩
  exact ⟨i,h,fun l z => j _ ⟨l,z,rfl⟩⟩

def Approx (G H D : Arcs) (f : Nat × Nat → Nat) (a b : Nat) :=
  ∀ d∈D, ∀ i, Dist G f d i → ∃ t, Dist H f d t ∧ b*t ≤ a*i

theorem distanceIff : Approx G H D f a b ↔ ∀ K, Serves G H D f a b K := by
  constructor
  · intro h K d j l q _
    obtain ⟨i,u⟩ := best (f:=f) (d:=d) q
    obtain ⟨t,⟨⟨w,pw,rfl⟩,_⟩,z⟩ := h d j i u
    exact ⟨w,pw,Nat.le_trans z (Nat.mul_le_mul_left a (u.2 l q))⟩
  rintro h d j i ⟨⟨l,q,rfl⟩,_⟩
  obtain ⟨w,pw,u⟩ := h (fare f l) d j l q (Nat.le_refl _)
  obtain ⟨i,z⟩ := best (f:=f) (d:=d) pw
  exact ⟨_,z,Nat.le_trans (Nat.mul_le_mul_left _ (z.2 w pw)) u⟩

/-- Restriction of Definition 21 to positive integer instances.
Unreachable pairs impose no obligation, and all demands are distinct. -/
def Universal (n p a b m : Nat) :=
  ∀ (G D : Arcs) (f : Nat × Nat → Nat),
    G.Nodup → D.Nodup → Within G (List.range n) → Within D (List.range n) →
    D.length=p → (∀ e∈G, 0<f e) →
    ∃ H, H.Sublist G ∧ H.length≤m ∧ Approx G H D f a b

theorem capIff : Cap n p a b m ↔ Universal n p a b m := by
  simp only [Universal,Cap,distanceIff]

def ADP (n p a b m : Nat) :=
  Universal n p a b m ∧ ∀ j, Universal n p a b j → m≤j

theorem existsADP (n p : Nat) (ha : b≤a) : ∃ m, ADP n p a b m := by
  apply leastSize (Universal n p a b) (n*n)
  intro G D f nd _ w _ _ _
  refine ⟨G,List.Sublist.refl _,?_,fun _ _ i h => ⟨i,h,Nat.mul_le_mul_right i ha⟩⟩
  have h := nd.length_le_of_subset (l₂:=Distance.square (List.range n))
    (fun {e} m => squareMem.mpr (w e m))
  simpa [squareSize] using h

theorem strongBound (hn : 2≤n) (fit : p≤n*n) (hb : 0<b)
    (bound : Universal n p a b m) (sys : Strong.Admits n p B) : B≤5*m := by
  obtain ⟨k,rp⟩ := existsRP (List.nodup_range (n:=n)) p
  exact Nat.le_trans (Strong.lemma45 hn fit rp sys)
    (Nat.mul_le_mul_left _ (online (capIff.mpr bound) fit hb (by omega) rp))

/-- Any finite stretch, independent of the cutoff, via the lattice system. -/
theorem ordinaryBound (hn : 2≤n) (hp : 0<p) (fit : p≤n*n) (hb : 0<b)
    (bound : Universal n p a b m) (sys : Feasible false n p k T) (hk : 3≤k) :
    T ≤ 1980*m := by
  obtain ⟨B,opt⟩ := Strong.existsOpt (by omega : 0<n) p
  rw [show 1980=396*5 by rfl,Nat.mul_assoc]
  exact Nat.le_trans (Strong.Compare.finiteComparison (by omega) hp sys hk opt)
    (Nat.mul_le_mul_left _ (strongBound hn fit hb bound opt.1))

/-- Literal weighted stretch of L50, whenever D21 defines that stretch.
This includes the small-cutoff case without any detour assumption. -/
theorem lemma50 (hn : 2≤n) (hp : 0<p) (fit : p≤n*n)
    (sys : Maximum false n p k T) (domain : T≤2*p*k)
    (bound : Universal n p (2*p*k) T m) : T≤1980*m := by
  have pt := sys.2 _ (seed false n p k (by omega))
  have hb : 0<T := by omega
  by_cases h : 3≤k
  · exact ordinaryBound hn hp fit hb bound sys.1 h
  obtain ⟨B,opt⟩ := Strong.existsOpt (by omega : 0<n) p
  have := (Strong.theorem29 (by omega) hp opt).2.1
  have := strongBound hn fit hb bound opt.1
  have := Nat.mul_le_mul_left (2*p) (show k≤2 by omega)
  omega

end Bridge.Clean.Stretch
