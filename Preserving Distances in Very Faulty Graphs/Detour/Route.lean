import Detour.Size
namespace VeryFaulty.Detour
open Source Node

variable {d r : ℕ}

def Live (z : Job d r) (x y : Node d r) :=
  Arc x y ∧ (x,y) ≠ gate z ∧ y ∈ nodes d r

theorem along {V : Type} {R : Rel V} (f : ℕ → V) {u v : ℕ} (hu : u ≤ v)
    (h : ∀ t, u ≤ t → t < v → R (f t) (f (t+1))) :
    Path R (f u) (f v) (v-u) := by
  induction v,hu using Nat.le_induction with
  | base => rw [Nat.sub_self]; exact .nil _
  | succ v hv ih =>
    rw [Nat.succ_sub hv]
    exact (ih (fun t a b => h t a (by omega))).append (h v hv (by omega))

theorem available (z : Job d r) :
    Path (Live z) (base 0) (base (M d r)) (M d r+toll d r) := by
  obtain ⟨h₁,h₂,h₃⟩ := inside z
  have hw := small z
  have first := along (R := Live z) base (Nat.zero_le (rank z))
    (fun t _ ht => ⟨.main t,fun bad => (Nat.ne_of_lt ht)
      (Node.base.inj (Prod.mk.inj bad).1),bmem (by omega)⟩)
  have last := along (R := Live z) base (show rank z+1 ≤ M d r from h₁)
    (fun t ht ht' => ⟨.main t,fun bad => (by omega : t ≠ rank z)
      (Node.base.inj (Prod.mk.inj bad).1),bmem (by omega)⟩)
  have a : Live z (base (rank z)) (enter (row z) (slot z)) :=
    ⟨.take z,by simp [gate],emem _ (by omega)⟩
  have b := along (R := Live z) (enter (row z))
    (show slot z ≤ entry z by unfold entry; omega)
    (fun t _ ht => ⟨.grow _ t,by simp [gate],emem _ (by unfold entry at ht; omega)⟩)
  have c : Live z (enter (row z) (entry z)) (grid (loc z 0)) :=
    ⟨by rw [lzero]; exact .into z,by simp [gate],gmem _ _ (by omega)⟩
  have line := along (R := Live z) (fun t => grid (loc z t)) (Nat.zero_le (K r))
    (fun t _ ht => ⟨by rw [lsucc]; exact .hop _ _ (Nat.zero_lt_of_lt (xpos _)),
      by simp [gate],gmem _ _ ht⟩)
  have e : Live z (grid (loc z (K r))) (leave (col z) (exitTime z)) :=
    ⟨.out z,by simp [gate],lmem _ (by unfold exitTime; omega)⟩
  have f := along (R := Live z) (leave (col z))
    (show exitTime z ≤ K r+slot z by unfold exitTime; omega)
    (fun t _ ht => ⟨.rise _ t,by simp [gate],lmem _ (by omega)⟩)
  have g : Live z (leave (col z) (K r+slot z)) (base (rank z+1)) :=
    ⟨.back z,by simp [gate],bmem h₁⟩
  have route := (((((((first.append a).join b).append c).join line).append e).join f).append g).join last
  convert route using 1
  unfold toll entry exitTime
  omega

abbrev V (d r : ℕ) := ↥(nodes d r)
def B (d r i : ℕ) (hi : i ≤ M d r) : V d r := ⟨base i,bmem hi⟩
def src (d r : ℕ) := B d r 0 (Nat.zero_le _)
def dst (d r : ℕ) := B d r (M d r) le_rfl
noncomputable def failed (z : Job d r) :=
  (B d r (rank z) (inside z).1.le,B d r (rank z+1) (inside z).1)

noncomputable def graph (d r : ℕ) : Edges (V d r) := by
  classical
  exact Finset.univ.filter fun (x,y) => Arc x.val y.val

def InGraph {A : Type} (G : Edges A) : Rel A := fun x y => (x,y) ∈ G

theorem graph_mem (x y : V d r) : (x,y) ∈ graph d r ↔ Arc x.val y.val := by
  simp [graph]

theorem legal (z : Job d r) : failed z ∈ graph d r :=
  (graph_mem _ _).mpr (.main _)

theorem witness (z : Job d r) :
    Path (InGraph ((graph d r).erase (failed z))) (src d r) (dst d r) (M d r+toll d r) := by
  have lift {x y : Node d r} {m : ℕ} (p : Path (Live z) x y m) :
      ∀ (hx : x ∈ nodes d r) (hy : y ∈ nodes d r),
      Path (InGraph ((graph d r).erase (failed z))) ⟨x,hx⟩ ⟨y,hy⟩ m := by
    induction p with
    | nil => exact fun _ _ => .nil _
    | step e _ ih =>
      intro hx hy
      refine .step (Finset.mem_erase.mpr ⟨?_,(graph_mem _ _).mpr e.1⟩) (ih e.2.2 hy)
      intro h
      exact e.2.1 (Prod.ext (congrArg Subtype.val (Prod.mk.inj h).1)
        (congrArg Subtype.val (Prod.mk.inj h).2))
  exact lift (available z) (src d r).property (dst d r).property

end VeryFaulty.Detour
