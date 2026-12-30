import DPBoundary
set_option autoImplicit false
namespace Bridge.Clean.Distance
open scoped Classical
variable {V R : Type} {G H D : List (V × V)} {x y z a b : V} {i j k n p T : Nat}
  {l m u v w : List (V × V)} {e d q : V × V}
variable {C : Costs V}

variable {S B : List (V × V)} {h : Nat}

/-- Expanded description of an augmented route. Each shortcut contributes one hop
and stands for a minimum-cost walk in the original graph. -/
inductive Route (C : Costs V) (G S : List (V × V)) :
    V → V → List (V × V) → Nat → Prop
| halt (x : V) : Route C G S x x [] 0
| arc {x y z : V} {l : List (V × V)} {k : Nat} : (x,y)∈G → Route C G S y z l k → Route C G S x z ((x,y)::l) (k+1)
| jump {x y z : V} {l m : List (V × V)} {k : Nat} : (x,y)∈S → Min C G x y m → Route C G S y z l k →
    Route C G S x z (m++l) (k+1)

def Hopset (C : Costs V) (G S : List (V × V)) (h : Nat) :=
  ∀ ⦃x y l⦄, Path G x y l → ∃ m k, Min C G x y m ∧ Route C G S x y m k ∧ k≤h

def Built (C : Costs V) (G B : List (V × V)) (d : V × V) :=
  ∀ l, Min C G d.1 d.2 l → ∃ m, Path B d.1 d.2 m ∧ C.le m l

theorem Built.more (s : Built C G B d) (a : B ⊆ H) : Built C G H d := by
  intro l p
  obtain ⟨m,i,j⟩ := s l p
  exact ⟨_,i.change (fun _ t => a (i.subset t)),j⟩

theorem Costs.plus (a : C.le l u) (b : C.le m v) : C.le (l++m) (u++v) :=
  C.trans ((C.wrap l u [] m).mpr a) (by simpa using (C.wrap m v u []).mpr b)

theorem Costs.plusCancel (a : C.le (l++m) (u++m)) : C.le l u :=
  (C.wrap l u [] m).mp a

def Positive (C : Costs V) (G : List (V × V)) :=
  ∀ e∈G, ¬ C.le [e] []

theorem Positive.stable (a : Positive C G) : Stable C G := by
  have g : ∀ ⦃x y l⦄, Path G x y l → C.le [] l := by
    intro x y l f
    induction f with
    | nil => exact C.refl _
    | step e _ ih => exact Costs.plus ((C.total [] [_]).resolve_right (a _ e)) ih
  exact fun _ _ p => g p

theorem Route.walk (r : Route C G S x y l k) : Path G x y l := by
  induction r with
  | halt => exact .nil _
  | arc e _ ih => exact .step e ih
  | jump _ a _ ih => exact a.1.join ih

theorem Route.nonneg (a : Positive C G) (r : Route C G S x y l k) : C.le [] l := by
  have g := r.walk
  clear r
  induction g with
  | nil => exact C.refl _
  | step e _ ih => exact Costs.plus ((C.total [] [_]).resolve_right (a _ e)) ih

theorem Route.expand (r : Route C G S x y l k) (pos : Positive C G)
    (fit : ∀ d∈S, ∀ t, Min C G d.1 d.2 t → C.le t l → Built C G B d) :
    ∃ (w m : List (V × V)), w ⊆ G ∧ w.length ≤ k ∧ Path (w++B) x y m ∧ C.le m l := by
  induction r with
  | halt => exact ⟨[],[],by simp,Nat.le_refl _,.nil _,C.refl _⟩
  | @arc x y z l k e _ ih =>
    have t : C.le l ((x,y)::l) :=
      Costs.plus ((C.total [] [_]).resolve_right (pos _ e)) (C.refl l)
    obtain ⟨w,m,subw,i,j,r⟩ := ih (fun d a u g h => fit d a u g (C.trans h t))
    exact ⟨(x,y)::w,(x,y)::m,List.cons_subset.mpr ⟨e,subw⟩,Nat.succ_le_succ i,.step (by simp)
      (j.change (fun _ b => List.mem_cons_of_mem _ (j.subset b))),
      Costs.plus (C.refl [(x,y)]) r⟩
  | @jump x y z l m k i j tail ih =>
    have t : C.le m (m++l) := by simpa using Costs.plus (C.refl m) (tail.nonneg pos)
    have a : C.le [] m := Route.nonneg pos (Route.jump i j (Route.halt y) |>
      fun v => by simpa using v)
    obtain ⟨u,p,q⟩ := fit (x,y) i m j t m j
    obtain ⟨w,v,subw,b,c,d⟩ := ih (fun e f g h r => fit e f g h
      (C.trans r (Costs.plus a (C.refl l))))
    exact ⟨w,u++v,subw,by omega,(p.change (fun _ o => List.mem_append_right w
      (p.subset o))).join c,Costs.plus q d⟩

end Bridge.Clean.Distance
