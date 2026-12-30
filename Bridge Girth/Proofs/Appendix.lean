import Extremal
set_option autoImplicit false
namespace Bridge.Clean
variable {P V : Type} {E : Edge P V} {A : P → P → Prop}
  {s : Rows P V} {ps : List P} {vs : List V} {n p T b : Nat}

/-- An actual finite girth, as opposed to a lower bound at one cutoff. -/
def Girth (E : Edge P V) (A : P → P → Prop) (b : Nat) :=
  2 ≤ b ∧ Free E A (b-1) ∧ ¬ Free E A b

/-- Support sizes are comparable. The last two inequalities compare the
output and input averages by cross multiplication. -/
def Comparable (n T m U : Nat) :=
  m ≤ n ∧ n ≤ 32*m ∧ T*m ≤ 16*(U*n) ∧ U*n ≤ 32*(T*m)

theorem compare (m U : Nat) (budget : m ≤ n) (large : n ≤ 32*m)
    (lower : T ≤ 16*U) (upper : U ≤ T) : Comparable n T m U := by
  refine ⟨budget,large,?_,?_⟩
  · rw [← Nat.mul_assoc]; exact Nat.mul_le_mul lower budget
  · rw [Nat.mul_left_comm 32]; exact Nat.mul_le_mul upper large

def Preserved (o : Bool) (n p b T : Nat) : Prop :=
  ∃ (Q W : Type) (F : Edge Q W) (B : Q → Q → Prop)
    (u : Rows Q W) (l : List Q) (r : List W),
    Mode o B ∧ Data F u l r ∧ Free F B (b-1) ∧
    u.length ≤ T ∧ T ≤ 16 * u.length ∧
    Regular u Prod.fst l p T ∧ Regular u Prod.snd r n T ∧
    Comparable p T l.length u.length ∧ Comparable n T r.length u.length

theorem toPreserved {o : Bool} (sol : CleanWitness o n p (b-1) T)
    (hn : n ≤ T) (hp : p ≤ T) : Preserved o n p b T := by
  obtain ⟨Q,W,F,B,u,l,r,mode,d,free,hi,lo,L,R⟩ := sol
  exact ⟨Q,W,F,B,u,l,r,mode,d,free,hi,lo,L,R,
    compare _ _ L.size.2 (L.dense hp).1 lo hi,
    compare _ _ R.size.2 (R.dense hn).1 lo hi⟩

/-- Dense Lemma 75. The finite-girth bound is one greater than the
corresponding Lemma 10 cutoff. No extremality assumption is needed. -/
theorem lemma75 (o : Bool) (mode : Mode o A) (d : Data E s ps vs)
    (hn : vs.length ≤ s.length) (hp : ps.length ≤ s.length)
    (girth : Girth E A b) (range : b ≤ if o then 4 else 7) :
    Preserved o vs.length ps.length b s.length := by
  have pos : 0 < s.length := by
    apply Nat.pos_of_ne_zero
    intro eq
    apply girth.2.2
    intro p m v e _ w
    have h := List.length_pos_of_mem (show (p,v 0) ∈ s from (d.sys.support w.river).1)
    omega
  apply toPreserved _ hn hp
  cases o with
  | false =>
    change A = All at mode
    subst A
    exact (d.unorderedSix pos girth.2.1 (by simp at range; omega)).witness rfl
  | true =>
    change Strict A at mode
    exact (d.orderedThree pos girth.2.1 (by simp at range; omega)).witness mode.lift

theorem ordered75Linear (mode : Strict A) (d : Data E s ps vs)
    (hn : vs.length ≤ s.length) (hp : ps.length ≤ s.length)
    (pos : 0 < s.length) (lin : Linear E) (girth : Girth E A b) (range : b ≤ 6) :
    Preserved true vs.length ps.length b s.length :=
  toPreserved ((d.orderedFive pos girth.2.1 lin (by omega)).witness mode.lift) hn hp

namespace SparseObstruction
/-- Two copies of the path (0,1), supported on a possibly much larger ground set. -/
def table : Rows Nat Nat := [(0,0),(0,1),(1,0),(1,1)]
def edges : Edge Nat Nat := fun q x y => q ≤ 1 ∧ x = 0 ∧ y = 1

theorem incidence (p x : Nat) : inc table p x ↔ p ≤ 1 ∧ x ≤ 1 := by
  simp [inc,table]; omega

theorem instanceData (n : Nat) (hn : 2 ≤ n) :
    Data edges table [0,1] (List.range n) := by
  refine ⟨?_,by decide,by decide,List.nodup_range,?_,?_⟩
  · constructor
    · intro q x a; unfold edges at a; omega
    · intro q x y z a b; unfold edges at *; omega
    · intro q x y a; rw [incidence,incidence]; unfold edges at a; omega
    · intro q x y a b ne; rw [incidence] at a b; unfold edges; omega
  · rintro ⟨q,x⟩ mem
    have h := (incidence q x).mp mem
    simp; omega
  · rintro ⟨q,x⟩ mem
    have h := (incidence q x).mp mem
    exact List.mem_range.mpr (show x < n by omega)

theorem girthTwo {A : Nat → Nat → Prop} (a : A 0 1) : Girth edges A 2 := by
  refine ⟨by omega,?_,?_⟩
  · intro _ m _ _ le w; have := w.pos; omega
  · intro free
    refine free (r := 1) (v := id) (e := fun _ => 0) (m := 1) (by omega)
      ⟨⟨by omega,⟨by omega,rfl,rfl⟩,?_,fun _ _ => a,fun _ _ => by decide⟩,
        fun _ _ lt _ => Nat.ne_of_lt lt,?_⟩
    · intro i hi; rw [show i = 0 by omega]; exact ⟨by omega,rfl,rfl⟩
    · intro i j lt le; omega

/-- Even these necessary conditions of Lemma 75 cannot hold with one
absolute comparison constant when unused ground vertices are allowed. -/
def Necessary (C n T : Nat) : Prop :=
  ∃ (Q W : Type) (u : Rows Q W) (r : List W), r.Nodup ∧
    n ≤ C * r.length ∧ u.length ≤ C*T ∧ ∀ y ∈ r, 0 < mass u Prod.snd y

theorem obstruction (C : Nat) (o : Bool) :
    ∃ (n : Nat) (A : Nat → Nat → Prop), Mode o A ∧
      Data edges table [0,1] (List.range n) ∧ Girth edges A 2 ∧
      ¬ Necessary C (List.range n).length table.length := by
  let n := C*(C*4)+2
  let A : Nat → Nat → Prop := if o then (· < ·) else All
  refine ⟨n,A,?_,instanceData n (by unfold n; omega),girthTwo ?_,?_⟩
  · cases o
    · rfl
    · exact (show Strict (fun x y : Nat => x < y) from
        ⟨Nat.lt_irrefl, fun _ _ _ => Nat.lt_trans,fun _ _ => Nat.lt_or_gt_of_ne⟩)
  · cases o
    · exact True.intro
    · exact (show 0 < 1 by omega)
  · rintro ⟨Q,W,u,r,nd,lo,hi,positive⟩
    have count := minimum u Prod.snd r 1 nd positive
    rw [Nat.mul_one] at count
    have cap := Nat.mul_le_mul_left C (Nat.le_trans count hi)
    rw [List.length_range] at lo
    change C * r.length ≤ C * (C*4) at cap
    unfold n at lo
    omega
end SparseObstruction
end Bridge.Clean
