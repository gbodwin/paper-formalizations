import ForwardPairs
set_option autoImplicit false
namespace Bridge.Clean.Sampling
variable {P V X : Type} {s : Rows P V} {ps : List P} {vs : List V} {E : Edge P V}
  {a b q r t : P} {x y z u v : V} {h n d : Nat}
open scoped Classical
open Dye Time.Nest
variable {Y : Type} {l : List X} {m : List Y} {L C K p n' : Nat}

def table (l : List X) (f : X → List Y) : List (X × Y) :=
  l.flatMap (fun x => (f x).map (Prod.mk x))

@[simp] theorem member {f : X → List Y} {i : X} {j : Y} :
    (i,j)∈table l f ↔ i∈l ∧ j∈f i := by simp [table]

theorem tableND {f : X → List Y} (nd : l.Nodup) (ok : ∀ i∈l, (f i).Nodup) :
    (table l f).Nodup := by
  induction l with
  | nil => simp [table]
  | cons a l ih =>
    obtain ⟨no,b⟩ := List.nodup_cons.mp nd
    change ((f a).map (Prod.mk a) ++ table l f).Nodup
    apply List.nodup_append.mpr
    refine ⟨mapDistinct (ok _ (.head _)) (fun _ _ _ _ e => (Prod.mk.inj e).2),
      ih b (fun _ i => ok _ (.tail _ i)),?_⟩
    rintro x m y i rfl
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp m
    exact no (member.mp i).1

theorem size (l : List X) (f : X → List Y) :
    (table l f).length=total l (fun x => (f x).length) := by
  simp [table,List.length_flatMap,total]

theorem tableMin {f : X → List Y} (h : ∀ i∈l, n≤(f i).length) :
    l.length*n ≤ (table l f).length := by
  rw [size,← Dye.const]
  exact mon h

theorem tableMax {f : X → List Y} (h : ∀ i∈l, (f i).length≤n) :
    (table l f).length ≤ l.length*n := by
  rw [size,← Dye.const]
  exact mon h

noncomputable def raw (s : Rows P V) (E : Edge P V) (a : P) (x : V) := pos s (along E) (a,x)

theorem rising (D : Data E s ps vs) (e : E a x y) : raw s E a x < raw s E a y :=
  (rowSide D.sys).earlier (D.sys.support e).1 ⟨rfl,e⟩

theorem bounded (D : Data E s ps vs) (i : inc s a x) :
    raw s E a x < mass s Prod.fst a := by
  apply strict (P:=fun z => along E z (a,x)) (Q:=fun z => z.1=a) (a:=(a,x)) _ i (rowSide D.sys).irr rfl
  exact fun _ _ g => g.1

abbrev Mark (P V : Type) := P × P × P × V × V
noncomputable def label (s : Rows P V) (E : Edge P V) (h : Nat) (w : Mark P V) : P × P × Nat :=
  (w.1,w.2.1,(raw s E w.1 w.2.2.2.1 + raw s E w.2.1 w.2.2.2.2)/(h-1))

def valid (s : Rows P V) (E : Edge P V) (w : Mark P V) :=
  Hit s E w.1 w.2.1 w.2.2.1 w.2.2.2.1 w.2.2.2.2

noncomputable def sheet (s : Rows P V) (E : Edge P V) (ps : List P) (vs : List V) :=
  select (table ps (fun _ => table ps (fun _ => table ps (fun _ =>
    table vs (fun _ => vs))))) (valid s E)

theorem entries (D : Data E s ps vs) :
    (a,b,r,x,y)∈sheet s E ps vs ↔ Hit s E a b r x y := by
  refine ⟨fun i => (sel.mp i).2,fun w => sel.mpr ⟨?_,w⟩⟩
  have z := D.sys.support w.forward
  exact member.mpr ⟨D.row _ w.left,member.mpr ⟨D.row _ w.right,member.mpr
    ⟨D.row _ z.1,member.mpr ⟨D.col _ z.1,D.col _ z.2⟩⟩⟩⟩

theorem register (D : Data E s ps vs) : (sheet s E ps vs).Nodup :=
  sub.nodup (tableND D.labels (fun _ _ => tableND D.labels (fun _ _ =>
    tableND D.labels (fun _ _ => tableND D.vertices (fun _ _ => D.vertices)))))

def later (s : Rows P V) (E : Edge P V) (h : Nat) (i j : Mark P V) :=
  label s E h i=label s E h j ∧ E i.1 i.2.2.2.1 j.2.2.2.1 ∧
    E i.2.1 i.2.2.2.2 j.2.2.2.2

theorem direction (D : Board E s ps vs) {i j : Mark P V} (p : valid s E i) (q : valid s E j)
    (eq : label s E h i=label s E h j) (diff : i≠j) : later s E h i j ∨ later s E h j i := by
  obtain ⟨a,b,r,x,y⟩ := i
  obtain ⟨a',b',t,u,v⟩ := j
  obtain ⟨rfl,e⟩ := Prod.mk.inj eq
  obtain ⟨rfl,_⟩ := Prod.mk.inj e
  change Hit s E _ _ _ _ _ at p q
  have ne : r≠t := by
    rintro rfl
    have i := D.data.sys.support p.forward
    have j := D.data.sys.support q.forward
    have e := D.joint p.leftOther i.1 j.1 p.left q.left
    have g := D.joint p.rightOther i.2 j.2 p.right q.right
    change x=u at e;change y=v at g
    exact diff (by rw [e,g])
  rcases D.strict p q ne with k|k
  · exact .inl ⟨eq,k⟩
  exact .inr ⟨eq.symm,k⟩
end Bridge.Clean.Sampling
