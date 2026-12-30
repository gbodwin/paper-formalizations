import PortTravel
set_option autoImplicit false
open Hierarchy Hierarchy.Hop Hierarchy.Hop.Weighted Modular21
open scoped Classical
noncomputable section
namespace Ports
open Layout Modular
variable {W P Q : Type} {K l : ℕ} (B : Box W P K)

structure Data (B : Box W P K) (l : ℕ) (Q : Type) extends Routes B Q where
  table : B.cells.Queries l Q
  positive : 0<K
  zero : ∀ w, B.cells.tag K w = 0
  root : ∀ q a, table.hit q K a → a=0

theorem near {n : ℕ} {S : ℕ → ℕ → Prop} (sym : ∀ i j, S i j → S j i)
    (refl : ∀ i, S i i) (step : ∀ i, i<n → S i (i+1))
    {i j : ℕ} (u : i ≤ n) (v : j ≤ n) (s : j ≤ i+1) (t : i ≤ j+1) : S i j := by
  rcases lt_trichotomy i j with h|h|h
  · rw [show j=i+1 by omega];exact step _ (by omega)
  · rw [h];exact refl _
  rw [show i=j+1 by omega];exact sym _ _ (step _ (by omega))

theorem neighbours {G : Weighted W} (C : G.Cells K) (d : ℕ) (x y : W)
    (e : G.Adjacent x y) : C.tag d x = C.tag d y ∨ C.Link d (C.tag d x) (C.tag d y) := by
  by_cases h : C.tag d x = C.tag d y
  · exact .inl h
  exact .inr ⟨h,x,y,e,rfl,rfl⟩

theorem swap {G : Weighted W} (C : G.Cells K) (d a b : ℕ)
    (e : a=b ∨ C.Link d a b) : b=a ∨ C.Link d b a := by
  rcases e with h|⟨n,x,y,f,r,s⟩
  · exact .inl h.symm
  exact .inr ⟨Ne.symm n,y,x,Or.symm f,s,r⟩

variable (F : Alphabet l) [NeZero F.modulus] (hl : 2 ≤ l)

def firstTable : (firstBox F hl).cells.Queries l (Request F) where
  hit q d a := if d=0 then ∃ i ≤ l, a=num (path F q i) else a=0
  clock _ a := (decode (First F) a).1.val
  modulus _ := F.modulus
  coord _ a _ := (decode (First F) a).2.val
  code q _ _ := ray F q.1 q.2
  legal q _ _ _ := legal F q.1 q.2
  outer q r e := by
    have u := congrFun e false
    exact Prod.ext (Fin.ext (congrArg Ray.start u)) (Subtype.ext (Fin.ext (congrArg Ray.label u)))
  visit q d a h u := by
    have hd : d=0 := by omega
    subst d
    simp only [ite_true] at u
    obtain ⟨i,v,rfl⟩ := u
    rw [undo]
    exact ⟨by simp [path,v],fun b => by
      change pos _ _ (tick 0 (min i l) b) = _
      rw [min_eq_left v];rfl⟩
  next q d a b h u v _ s t := by
    have hd : d=0 := by omega
    subst d
    simp only [ite_true] at u v
    obtain ⟨i,hi,rfl⟩ := u
    obtain ⟨j,hj,rfl⟩ := v
    simp only [undo,path,min_eq_left hi,min_eq_left hj] at s t
    let C := (firstBox F hl).cells
    exact near (S:= fun i j => num (path F q i)=num (path F q j) ∨
      C.Link 0 (num (path F q i)) (num (path F q j)))
      (fun _ _ => swap C 0 _ _) (fun _ => .inl rfl)
      (fun i w => neighbours C 0 _ _ (.inl (pathEdge F q w))) hi hj s t
  parentHit _ _ _ _ := by simp [firstBox,bottom]
  readPort _ _ _ _ := 0
  assigned _ _ _ h _ _ := by omega

def firstData : Data (firstBox F hl) l (Request F) where
  toRoutes := firstRoutes F hl
  table := firstTable F hl
  positive := by decide
  zero _ := rfl
  root _ _ e := e
end Ports
end
