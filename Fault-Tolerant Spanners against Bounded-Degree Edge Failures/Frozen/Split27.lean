prelude
import Moving
import Init.Data.List.Perm
namespace Coordinate
open JointCover Fabric Moving
variable {A V : Type} [DecidableEq V] {g : A → V × V} {D : List A} {G : List (V × V)}
  {W q B H h s C i : Nat}

def port (g : A → V × V) (r : Bool) (a : A) := if r then (g a).2 else (g a).1
def Directed (g : A → V × V) (D : List A) (W : Nat) :=
  ∀ r v, mass D (fun a => hit v (port g r a)) ≤ W

theorem ports (l : ∀ v, load g D v ≤ W) : Directed g D W := by
  intro r x
  apply Nat.le_trans _ (l x)
  apply mono
  intro a _
  cases r <;> simp only [port,hit,incident,Bool.false_eq_true,↓reduceIte] <;>
    split <;> split <;> simp_all

theorem bin {J : List (A × Nat)} (hw : 0<W)
    (p : Palette.Proper (port g) J) (i : Nat) :
    Directed g ((J.filter (fun a => decide (a.2/W=i))).map Prod.fst) W := by
  intro r v
  let L := J.filter (fun a => decide (a.2/W=i))
  let R := L.filter (fun a => decide (port g r a.1=v))
  rw [mapMass]
  have eq : mass L (fun a => hit v (port g r a.1)) = R.length := by
    unfold R
    generalize L = K
    induction K with
    | nil => rfl
    | cons x xs ih =>
      rw [mcons,List.filter_cons,ih];simp only [hit,decide_eq_true_eq]
      split <;> simp_all [Nat.add_comm]
  rw [eq]
  let M := R.map (fun a => a.2%W)
  have nd : M.Nodup := by
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp_of_mem _ ((p r).filter (fun a => decide (a.2/W=i)) |>.filter
      (fun a => decide (port g r a.1=v)))
    intro a b l u ne e
    obtain ⟨l,x⟩ := List.mem_filter.mp l
    obtain ⟨u,y⟩ := List.mem_filter.mp u
    apply ne ((of_decide_eq_true x).trans (of_decide_eq_true y).symm)
    have m := of_decide_eq_true (List.mem_filter.mp l).2
    have n := of_decide_eq_true (List.mem_filter.mp u).2
    have z := Nat.mod_add_div a.2 W
    rw [e,m,←n,Nat.mod_add_div] at z
    exact z.symm
  have sub : M ⊆ List.range W := by
    intro x h;obtain ⟨a,_,rfl⟩ := List.mem_map.mp h
    exact List.mem_range.mpr (Nat.mod_lt _ hw)
  simpa [M] using nd.length_le_of_subset sub

theorem spread (hw : 0<W) (l : Directed g D (q*W))
    (limit : ∀ X : List A, X ⊆ D → Directed g X W → X.length ≤ C) :
    D.length ≤ q*C := by
  obtain ⟨J,eq,p,c⟩ := Palette.color (port g) D l
  let group := fun i => J.filter (fun a => decide (a.2/W=i))
  have z : J.length ≤ mass (List.range q) (fun i => (group i).length) := by
    have cnt (i : Nat) : (group i).length=mass J (fun a => hit i (a.2/W)) := by
      unfold group
      clear eq p c
      induction J with
      | nil => rfl
      | cons x xs ih =>
        rw [List.filter_cons,mcons,←ih]
        simp only [hit,decide_eq_true_eq]
        split <;> simp [Nat.add_comm]
    simp only [cnt]
    rw [swapMass]
    apply Nat.le_trans (Nat.le_of_eq (by simp [mconst] : J.length=mass J (fun _ => 1)))
    apply mono
    intro a ha
    have t := summand (List.mem_range.mpr ((Nat.div_lt_iff_lt_mul hw).mpr (c a ha)))
      (fun i => hit i (a.2/W))
    simpa [hit] using t
  have b : mass (List.range q) (fun i => (group i).length) ≤ mass (List.range q) (fun _ => C) := by
    apply mono
    intro i _
    have sub : (group i).map Prod.fst ⊆ D := by
      rw [←eq];exact List.map_subset _ (List.filter_sublist.subset)
    simpa only [List.length_map] using limit _ sub (bin hw p i)
  rw [mconst,List.length_range] at b
  rw [←eq,List.length_map]
  exact Nat.le_trans z b
end Coordinate
