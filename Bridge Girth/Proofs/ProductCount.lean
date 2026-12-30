import ProductArc
set_option autoImplicit false
namespace Bridge.Clean.Offline
open Hop Hop.Core Distance Distance.Online
open scoped Classical
variable {P V Q W : Type} {E : Edge P V} {F : Edge Q W} {A : P → P → Prop}
  {s : Rows P V} {ps : List P} {vs : List V} {n p T k : Nat}

namespace Cut
open Dye
variable {I : Type} {color : P → I} {L : I → Nat → W → Prop} {r : P}
    {m t h B : Nat} {deleted : W → V → Prop}

variable {cs : List I} {ws : List W} {points : List (I × V)} {loss : Nat}

def Alive (L : I → Nat → W → Prop) (t : Nat) (S : W → Prop) (i : I) :=
  ∀ j, j<t → ∃ y, L i j y ∧ ¬ S y

def Robust (cs : List I) (ws : List W) (L : I → Nat → W → Prop) (t loss : Nat) :=
  ∀ S : W → Prop, 16*count ws S ≤ ws.length → count cs (fun i => ¬ Alive L t S i) ≤ loss

def Covered (s : Rows P V) (color : P → I) (cs : List I) (points : List (I × V)) :=
  points.Nodup ∧ ∀ z∈points, z.1∈cs ∧ ∃ r, color r=z.1 ∧ inc s r z.2

def survives (L : I → Nat → W → Prop) (t : Nat) (deleted : W → V → Prop) (z : I × V) :=
  Alive L t (fun y => deleted y z.2) z.1

noncomputable def cost (ws : List W) (vs : List V) (deleted : W → V → Prop) :=
  total vs (fun x => count ws (fun y => deleted y x))

theorem lost (d : Data E s ps vs) (q : Covered s color cs points)
    (h : Robust cs ws L t loss) (eq : cs.length=ws.length) (del : W → V → Prop) :
    count points (fun z => ¬ survives L t del z) ≤ vs.length*loss + 16*cost ws vs del := by
  let bad := select points (fun z => ¬ survives L t del z)
  have cap : ∀ x∈vs, mass bad Prod.snd x ≤ loss + 16*count ws (fun y => del y x) := by
    intro x _
    let F := select bad (fun z => z.2=x)
    have nd : F.Nodup := sub.nodup (sub.nodup q.1)
    have unique : ∀ a∈F, ∀ b∈F, a.1=b.1 → a=b :=
      fun _ i _ j e => Prod.ext e ((sel.mp i).2.trans (sel.mp j).2.symm)
    by_cases light : 16*count ws (fun y => del y x) ≤ ws.length
    · have b := h _ light
      apply Nat.le_trans _ (Nat.le_trans b (Nat.le_add_right _ _))
      apply cardMap (f:=Prod.fst) nd _ _ unique
      rintro ⟨i,z⟩ m
      have zx : z=x := (sel.mp m).2
      subst z
      obtain ⟨p,no⟩ := sel.mp (sel.mp m).1
      exact sel.mpr ⟨(q.2 _ p).1,no⟩
    have b : F.length ≤ cs.length :=
      cardMap nd cs (fun _ m => (q.2 _ (sel.mp (sel.mp m).1).1).1) unique
    exact Nat.le_trans b (by omega)
  have a := mon cap
  have fit : ∀ z∈bad, z.2∈vs := by
    intro z m
    obtain ⟨_,_,i⟩ := (q.2 _ (sel.mp m).1).2
    exact d.col _ i
  rw [Time.Nest.totalMass d.vertices fit,add,Dye.const,scale] at a
  exact a

theorem goodCells (q : Covered s color cs points) (del : W → V → Prop) :
    count points (survives L t del) ≤ (retained s (Good color L t del)).length := by
  let u := retained s (Good color L t del)
  apply Time.Nest.Scale.Iter.byChoice (fun z e => (color e.1,e.2)=z) (sub.nodup q.1)
  · rintro ⟨i,x⟩ m
    obtain ⟨p,h⟩ := sel.mp m
    obtain ⟨r,e,a⟩ := (q.2 _ p).2
    change color r=i at e
    subst i
    exact ⟨(r,x),sel.mpr ⟨a,h⟩,rfl⟩
  exact fun _ _ _ a b => a.symm.trans b

theorem productive (d : Data E s ps vs) (p : 0<t)
    (c : ∀ r∈ps, mass s Prod.fst r ≤ B) (del : W → V → Prop) :
    (retained s (Good color L t del)).length ≤
      ps.length*t+B*count ps (Connected s E color L t del) := by
  let l := retained s (Good color L t del)
  have b : ∀ r∈ps, mass l Prod.fst r ≤ t + B * flag (Connected s E color L t del r) := by
    intro r i
    by_cases h : t ≤ mass l Prod.fst r
    · have j := lemma63 d p h
      have k : mass l Prod.fst r ≤ B := Nat.le_trans (mono sub) (c r i)
      simp only [flag,ite_eq_left j,Nat.mul_one]
      omega
    omega
  have a := mon b
  rw [Time.Nest.totalMass (l:=l) (f:=Prod.fst) d.labels (fun z m => d.row _ (sel.mp m).1),
    add,Dye.const,scale,flags] at a
  exact a

/-- Direct aggregate form of Claims 59–62 and Lemma 63. -/
theorem survival (d : Data E s ps vs) (p : 0<t) (q : Covered s color cs points)
    (h : Robust cs ws L t loss) (eq : cs.length=ws.length)
    (c : ∀ r∈ps, mass s Prod.fst r ≤ B) (del : W → V → Prop) :
    points.length ≤ vs.length*loss + 16*cost ws vs del + ps.length*t +
      B*count ps (Connected s E color L t del) := by
  have := lost d q h eq del
  have := part points (survives L t del)
  have := Nat.le_trans (goodCells (L:=L) (t:=t) q del) (productive d p c del)
  omega

theorem cutLower (d : Data E s ps vs) (p : 0<t) (q : Covered s color cs points)
    (h : Robust cs ws L t loss) (eq : cs.length=ws.length)
    (c : ∀ r∈ps, mass s Prod.fst r ≤ B) (del : W → V → Prop)
    (target : Nat) (success : count ps (Connected s E color L t del) ≤ target) :
    points.length ≤ vs.length*loss + ps.length*t + B*target + 16*cost ws vs del := by
  have := survival d p q h eq c del
  have := Nat.mul_le_mul_left B success
  omega
end Cut
end Bridge.Clean.Offline
