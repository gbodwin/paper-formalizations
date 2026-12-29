prelude
import Singleton49
namespace Select49
open JointCover Coordinate Event38
variable {J V : Type} [DecidableEq V] {G : List (V × V)}
  {js : List J} {ts : J → List V} {W h s q B : Nat}

structure Padded (G : List (V × V)) (js : List J) (ts : J → List V) (q : Nat) : Prop where
  clean : js.Nodup
  distinct : ∀ i ∈ js, (ts i).Nodup
  overlap : ∀ z, mass js (fun i => if z ∈ ts i then 1 else 0) ≤ q
  ball : ∀ x, ∃ i ∈ js, x ∈ ts i ∧ ∀ z, Adj G x z → z ∈ ts i

def order (ts : J → List V) (i : J) := (ts i).length
def vert (ts : J → List V) (i : J) := (ts i).get
def reg (ts : J → List V) (i : J) (z : V) := decide (z ∈ ts i)
def chosen (js : List J) (ts : J → List V) (W B : Nat) :=
  js.filter fun i => decide (floorLoad W B ≤ order ts i)
def Short (G : List (V × V)) (ts : J → List V) (js : List J) (h : Nat) :=
  ∀ i ∈ js, ∀ x ∈ ts i, ∀ y ∈ ts i, AtMost id G h (x,y)

theorem ceil {u d k : Nat} (p : 0<d) (a : 0<u) (h : u≤d*k) : floorLoad u d ≤ k := by
  unfold floorLoad
  apply (Nat.div_lt_iff_lt_mul p).mpr
  rw [Nat.mul_comm];omega

theorem selected (pad : Padded G js ts q) (ex : Expands G W h s B) (wide : 0<s*h)
    (loop : ∀ e ∈ G, e.1≠e.2) (pw : 0<W) (pb : 0<B) (x y : V) (e : Adj G x y) :
    ∃ i ∈ chosen js ts W B, x ∈ ts i ∧ ∀ z, Adj G x z → z ∈ ts i := by
  obtain ⟨i,m,c,o⟩ := pad.ball x
  have ne : x≠y := e.elim (loop _) (fun m => Ne.symm (loop _ m))
  have w := capacity ex wide e ne o
  rw [Nat.mul_comm] at w
  exact ⟨i,List.mem_filter.mpr ⟨m,decide_eq_true (ceil pb pw w)⟩,c,o⟩

theorem geo (pad : Padded G js ts q) (ex : Expands G W h s B) (wide : 0<s*h)
    (loop : ∀ e ∈ G, e.1≠e.2) (pw : 0<W) (pb : 0<B)
    (diam : Short G ts (chosen js ts W B) h) :
    ClusterLaw.Geometry (n:=order ts) id G (chosen js ts W B) (vert ts) (reg ts) q h 1 := by
  refine ⟨pad.clean.filter _,?_,?_,?_,?_,?_⟩
  · rintro ⟨x,y⟩ he
    obtain ⟨i,a,u,v⟩ := selected pad ex wide loop pw pb x y (.inl he)
    have m := v y (.inl he)
    exact ⟨i,a,by simp [inside,reg,u,m]⟩
  · intro z
    simp only [present,reg,decide_eq_true_eq]
    exact Nat.le_trans (filter_mass _ _ _) (pad.overlap z)
  · intro i m u v
    exact diam i m _ (List.get_mem _ u) _ (List.get_mem _ v)
  · intro i a
    have pos : 0<order ts i := Nat.le_trans (Nat.succ_pos _) (of_decide_eq_true (List.mem_filter.mp a).2)
    refine ⟨fun z => if e : z ∈ ts i then
      ⟨_,List.idxOf_lt_length_of_mem e⟩ else ⟨0,pos⟩,?_⟩
    intro z t
    have m := of_decide_eq_true t
    simp only [m,↓reduceDIte]
    exact List.getElem_idxOf (List.idxOf_lt_length_of_mem m)
  · intro i a z
    rw [show mass (LocalGraph.vs (order ts i)) (fun x => hit z (vert ts i x)) =
      mass (ts i) (hit z) from WalkMix.enumerate _ _]
    by_cases u : z ∈ ts i
    · simpa [reg,present,u] using Fabric.oneHit (pad.distinct i (List.mem_filter.mp a).1) z
    · apply Nat.le_trans (mono (z:=fun _=>0) ?_)
      · simp [mconst]
      · intro x hx
        have n : z ≠ x := by intro e;exact u (e.symm ▸ hx)
        simp [hit,Ne.symm n]
end Select49
