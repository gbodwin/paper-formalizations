import Stars29
set_option autoImplicit false
open Hierarchy Modular21 Periodic61 Unequal Terminal
open scoped Classical
noncomputable section
namespace Tower
variable {l t γ r d h D : ℕ} {V X Y : Type} (F J : Alphabet l)
  (P : Unequal.Ports F J V)


namespace Star
open Fintype
variable [Fintype V] {E : V → V → Prop} {H : V → ℕ} (S : System E H)
abbrev Box := Fin (2*l-1) × Site F J
abbrev Slots (t : ℕ) := (Box F J × S.Slot) ⊕ ((Bridge F J × Fin t) × Bool)
abbrev Hubs (t : ℕ) := (Box F J × S.Hub) ⊕ (Bridge F J × Fin t)

def anchor (t : ℕ) : Slots F J S t → Hubs F J S t
  | .inl (b,i) => .inl (b,S.hub i)
  | .inr (b,_) => .inr b

def endPoint (t : ℕ) : Slots F J S t → Expanded F J t V
  | .inl ((i,x),j) => .inr (.inl (i,x,S.tip j))
  | .inr ((e,j),b) => wire F J P t e (if b then j.val+1 else j.val)

theorem budget (u : 2≤t) :
    letI := S.fin
    card (Slots F J S t) ≤ 4*card (Expanded F J t V) := by
  let _ := S.fin
  have c := Nat.mul_le_mul_left (card (Box F J)) S.small
  have e := Nat.mul_le_mul_left (card (Bridge F J)) (show t*2≤4*(t-1) by omega)
  simp only [Slots,Expanded,Box,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,
    Fintype.card_bool] at *
  ring_nf at c e ⊢
  omega

theorem cover {x y} (p : Piece F J P t (fun _ _ => E) x y) :
    ∃ i j, endPoint F J P S t i=x ∧ endPoint F J P S t j=y ∧ anchor F J S t i=anchor F J S t j := by
  cases p with
  | @inner i x u v h g e =>
    obtain ⟨a,b,rfl,rfl,m⟩ := S.full _ _ e
    let c : Box F J := (⟨i-1,by omega⟩,x)
    refine ⟨.inl (c,a),.inl (c,b),?_,?_,?_⟩
    · rw [put,dite_eq_left ⟨h,g⟩];rfl
    · rw [put,dite_eq_left ⟨h,g⟩];rfl
    simp [anchor,m]
  | @part e j h => exact ⟨.inr ((e,⟨j,h⟩),false),.inr ((e,⟨j,h⟩),true),rfl,rfl,rfl⟩

def combine [Inhabited V] (u : 2≤t)
    (lip : ∀ x y, track F J P t E x y → near
      (fill F J P (fun i _ => layer l t h i H) t x)
      (fill F J P (fun i _ => layer l t h i H) t y)) :
    System (track F J P t E) (fill F J P (fun i _ => layer l t h i H) t) where
  Hub := Hubs F J S t
  Slot := Slots F J S t
  fin := by letI := S.fin;infer_instance
  small := budget F J S u
  tip := endPoint F J P S t
  hub := anchor F J S t
  full x y p := by
    rcases p with e|e
    · exact cover F J P S e
    obtain ⟨i,j,a,b,m⟩ := cover F J P S e
    exact ⟨j,i,b,a,m.symm⟩
  tight := by
    rintro (⟨⟨i,x⟩,a⟩|⟨⟨e,j⟩,b⟩) (⟨⟨k,y⟩,c⟩|⟨⟨f,r⟩,d⟩) z <;> simp [anchor] at z
    · obtain ⟨⟨rfl,rfl⟩,z⟩ := z
      exact layers (t:=t) (h:=h) (l:=l) (i:=i.val+1) (by omega) (by omega) (S.tight a c z)
    obtain ⟨rfl,rfl⟩ := z
    cases b <;> cases d
    · exact ⟨Nat.le_succ _,Nat.le_succ _⟩
    · exact lip _ _ (.inl (.part (e:=e) j.isLt))
    · exact lip _ _ (.inr (.part (e:=e) j.isLt))
    exact ⟨Nat.le_succ _,Nat.le_succ _⟩
end Star
end Tower
end
