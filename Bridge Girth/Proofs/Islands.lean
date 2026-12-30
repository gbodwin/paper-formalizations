import Halve
set_option autoImplicit false
namespace Bridge.Clean.Hop
open Dye
variable {P V : Type} {s : Rows P V} {E : Edge P V} {A : P → P → Prop}
  {ps : List P} {vs : List V} {n p k T m L H i j c : Nat} {r q a : P} {x y z : V}

variable {f : V → Nat} {w d : Nat}
def copyEdge (E : Edge P V) (f : V → Nat) : Edge (P × Nat) V :=
  fun q x y => E q.1 x y ∧ f x=q.2 ∧ f y=q.2

def liftPoint (f : V → Nat) (z : P × V) := (key f z,z.2)

theorem copied (D : Data E s ps vs) (f : V → Nat)
    (fit : ∀ x ∈ vs, f x < d) :
    ∃ qs : List (P × Nat), qs.length ≤ ps.length*d ∧
      Data (copyEdge E f) (s.map (liftPoint f)) qs vs := by
  let l := ps.flatMap (fun r => (List.range d).map (Prod.mk r))
  obtain ⟨qs,nd,le,sub'⟩ := distinctCover l
  have mem : ∀ q x, inc (s.map (liftPoint f)) q x ↔ inc s q.1 x ∧ f x=q.2 := by
    rintro ⟨r,i⟩ x
    simp [inc,liftPoint,key]; grind
  refine ⟨qs,by simpa [l,List.length_flatMap,List.map_const',List.sum_replicate_nat] using le,
    ⟨?_,?_,?_,?_⟩,?_,nd,D.vertices,?_,?_⟩
  · exact fun h => D.sys.irr h.1
  · exact fun a b => ⟨D.sys.trans a.1 b.1,a.2.1,b.2.2⟩
  · intro q x y e
    obtain ⟨a,b⟩ := D.sys.support e.1
    exact ⟨(mem _ _).mpr ⟨a,e.2.1⟩,(mem _ _).mpr ⟨b,e.2.2⟩⟩
  · intro q x y h g ne
    obtain ⟨a,b⟩ := (mem _ _).mp h
    obtain ⟨c,e⟩ := (mem _ _).mp g
    exact (D.sys.total a c ne).imp (fun u => ⟨u,b,e⟩) (fun u => ⟨u,e,b⟩)
  · apply mapDistinct D.nd
    intro x _ y _ eq
    exact Prod.ext (congrArg (fun z => z.1.1) eq) (congrArg (fun z : (P × Nat) × V => z.2) eq)
  · intro z m
    obtain ⟨a,h,rfl⟩ := List.mem_map.mp m
    exact sub' (List.mem_flatMap.mpr ⟨_,D.row a h,List.mem_map.mpr
      ⟨_,List.mem_range.mpr (fit _ (D.col _ h)),rfl⟩⟩)
  intro z m
  obtain ⟨a,h,rfl⟩ := List.mem_map.mp m
  exact D.col _ h

theorem islands (free : Free E A k) (f : V → Nat) :
    Free (copyEdge E f) (ordered A) k := by
  intro r m v e le w
  have common : ∀ i, i ≤ m → f (v i)=r.2 := by
    intro i
    induction i with
    | zero => exact fun _ => w.river.2.1
    | succ i ih =>
      intro h
      have a := w.step i h
      exact a.2.2.trans (a.2.1.symm.trans (ih (by omega)))
  have same : ∀ i, i<m → (e i).2 = r.2 :=
    fun i h => (w.step i h).2.1.symm.trans (common i (by omega))
  have dif : ∀ i, i<m → (e i).1 ≠ r.1 :=
    fun i h eq => w.diff i h (Prod.ext eq (same i h))
  exact free (r := r.1) (v := v) (e := fun i => (e i).1) le
    ⟨⟨w.pos,w.river.1,fun i h => (w.step i h).1,
      fun i h => respects A (w.prior i h) (dif i h),dif⟩,w.nodes,
      fun i j lt h eq => w.paths i j lt h (Prod.ext eq ((same i (by omega)).trans (same j h).symm))⟩

theorem scatter (D : Data E s ps vs) (o : Strict A) (free : ∀ k, Free E A k)
    (eh : EH vs.length p H) (pd : 0<d)
    (cap : ∀ z ∈ s, mass s Prod.fst z.1 ≤ w*d) (room : 2*(w+1) ≤ L*L) :
    s.length ≤ 2*(L*((H+1)*(p+ps.length*d))) := by
  obtain ⟨f,t,ts,le,fit,short⟩ := halve D pd cap
  obtain ⟨qs,ql,dt⟩ := copied (D.subsetRows ts) f fit
  have b := bounded dt o.lift (fun k => islands ((free k).restrictTo (inc t)) f)
    eh (L := L) (fun r _ => by rw [massMap]; exact Nat.le_trans (short r) room)
  rw [List.length_map] at b
  exact Nat.le_trans le (Nat.mul_le_mul_left _ (Nat.le_trans b (Nat.mul_le_mul_left _
    (Nat.mul_le_mul_left _ (Nat.add_le_add_left ql _)))))

end Bridge.Clean.Hop
