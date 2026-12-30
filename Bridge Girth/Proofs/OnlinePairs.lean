import OnlineOrder
set_option autoImplicit false
namespace Bridge.Clean.Distance.Online
open scoped Classical
open Hop
variable {V P R : Type} {G H B F : List (V × V)} {x y z a b : V} {vs l t : List V}
variable {i j k n p T m : Nat} {e : V × V} {w : List (V × V)}
variable {E : Edge P V} {A : P → P → Prop} {s : Rows P V} {ps : List P} {r q : P}
variable {J : Edge Nat V} {S : Rows Nat V}
open Dye
variable {rs : List P}
variable {M U W : Arcs} {a₀ b₀ : Nat}

theorem ascSize (n : Nat) :
    n*n≤2*(select (square (List.range n)) Asc).length+n := by
  let l := List.range n
  let s := square l
  have g : s.Nodup := gridND List.nodup_range List.nodup_range
  let Z := select s (fun e => ¬Asc e)
  have d : Z.Nodup := sub.nodup g
  have a : count Z (fun e => e.2<e.1) ≤ (select s Asc).length := by
    apply cardMap (f:=Prod.swap) (sub.nodup d)
    · intro e j
      obtain ⟨x,y⟩ := squareMem.mp (sel.mp (sel.mp j).1).1
      exact sel.mpr ⟨squareMem.mpr ⟨y,x⟩,(sel.mp j).2⟩
    intro e _ f _ eq; exact Prod.ext (Prod.mk.inj eq).2 (Prod.mk.inj eq).1
  have diag : ∀ e∈Z, ¬ e.2<e.1 → e.1=e.2 := fun _ m h =>
    Nat.le_antisymm (Nat.le_of_not_lt h) (Nat.le_of_not_lt (sel.mp m).2)
  have b : count Z (fun e => ¬ e.2<e.1)≤l.length := by
    apply cardMap (f:=Prod.fst) (sub.nodup d)
    · intro e j;exact (squareMem.mp (sel.mp (sel.mp j).1).1).1
    intro e i f j eq
    exact Prod.ext eq ((diag _ (sel.mp i).1 (sel.mp i).2).symm.trans
      (eq.trans (diag _ (sel.mp j).1 (sel.mp j).2)))
  have c := part Z (fun e => e.2<e.1)
  have u : (select s Asc).length+Z.length=n*n := by
    simpa only [s,l,Z,count,squareSize,List.length_range] using part s Asc
  rw [show l.length=n from List.length_range] at b
  change n*n≤2*(select s Asc).length+n
  omega

theorem pairs (h : Win (List.range n) k p [] []) (hn : 2≤n) (fit : p≤n*n) : p≤4*k := by
  let E := select (square (List.range n)) Asc
  let F := E.take p
  let f := fun a b => decide (SpanGE a b)
  have tr : ∀ a b c, f a b=true → f b c=true → f a c=true := by
    simp only [f,decide_eq_true_eq];exact fun _ _ _ i j => Nat.le_trans j i
  have tot : ∀ a b, (f a b || f b a)=true := by simp only [f,Bool.or_eq_true,decide_eq_true_eq];exact fun _ _ => Nat.le_total _ _
  have e := List.mergeSort_perm F f
  have t : F.Sublist E := List.take_sublist _ _
  have g := t.nodup (sub.nodup (gridND List.nodup_range List.nodup_range))
  have a := List.pairwise_mergeSort tr tot F
  have r : F.length=min p E.length := List.length_take
  have v := truncate (by simp;omega) (by simp [Within]) List.nodup_nil List.nodup_nil h
    (show (List.mergeSort F f).length≤p by rw [e.length_eq,r];omega)
  have b := edges (e.nodup_iff.mpr g)
    (fun _ m => squareMem.mp (sel.mp (t.subset (e.mem_iff.mp m))).1)
    (fun _ m => (sel.mp (t.subset (e.mem_iff.mp m))).2)
    (a.imp (fun b => of_decide_eq_true b)) v
    (List.Subset.refl _) List.nodup_nil (by simp [Within]) (by simp) (by simp)
  rw [e.length_eq,r] at b
  have d : n*n≤2*E.length+n := ascSize n
  have := Nat.mul_le_mul_right n hn
  simp only [List.length_nil] at b
  omega

end Bridge.Clean.Distance.Online
