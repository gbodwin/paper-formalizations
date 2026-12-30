import Foreign
set_option autoImplicit false
namespace Bridge.Clean.Hop.Cone
open Dye
variable {P V : Type} {s : Rows P V} {E : Edge P V} {A : P → P → Prop}
  {ps : List P} {vs : List V} {n p k T m L H i j c : Nat} {r q a : P} {x y z : V}
variable {U : P × V → Int} {B : P × V → Nat} {G : Graph V} {l d : Nat}


theorem short (fit : ∀ ⦃x y c⦄, G x y c → x ∈ vs)
    (t : Trip G x y c m) :
    ∃ d j, d ≤ c ∧ j ≤ vs.length ∧ Trip G x y d j := by
  have aux : ∀ ⦃x y c m⦄, Trip G x y c m →
      ∃ l : List V, l.length = m ∧ (∀ z ∈ l, z ∈ vs) ∧
        (∀ z ∈ l, ∃ b k, b ≤ c ∧ k < m+1 ∧ Trip G z y b k) ∧
        (¬ l.Nodup → ∃ d j, d ≤ c ∧ j < m ∧ Trip G x y d j) := by
    intro u v b k w
    induction w with
    | stay => exact ⟨[],rfl,by simp,by simp,by simp⟩
    | @go x z y c d m edge path ih =>
      obtain ⟨l,eq,mem,suffix,shrink⟩ := ih
      refine ⟨x::l,by simp [eq],?_,?_,?_⟩
      · intro a h
        rcases List.mem_cons.mp h with rfl|h
        · exact fit edge
        exact mem _ h
      · intro a h
        rcases List.mem_cons.mp h with rfl|h
        · exact ⟨_,_,Nat.le_refl _,Nat.lt_succ_self _,.go edge path⟩
        obtain ⟨b,k,le,lt,p⟩ := suffix _ h
        exact ⟨b,k,by omega,by omega,p⟩
      intro fail
      by_cases h : x ∈ l
      · obtain ⟨b,k,le,lt,p⟩ := suffix _ h
        exact ⟨b,k,by omega,lt,p⟩
      obtain ⟨b,k,le,lt,p⟩ := shrink (fun nd => fail (List.nodup_cons.mpr ⟨h,nd⟩))
      exact ⟨c+b,k+1,by omega,by omega,.go edge p⟩
  induction m using Nat.strongRecOn generalizing c with
  | ind m ih =>
    obtain ⟨l,eq,mem,_,shrink⟩ := aux t
    by_cases h : l.Nodup
    · exact ⟨c,m,Nat.le_refl _,eq ▸ h.length_le_of_subset (fun _ m => mem _ m),t⟩
    obtain ⟨d,j,le,lt,p⟩ := shrink h
    obtain ⟨b,k,e,g,u⟩ := ih j lt p
    exact ⟨b,k,Nat.le_trans e le,g,u⟩

def reduced (E : Edge P V) (B : P × V → Nat) (n : Nat) (r : P) : Graph V :=
  fun x y d => ∃ c, outside E B r x y c ∧ d+1=(n+1)*c

theorem restore (t : Trip (reduced E B n r) x y d m) :
    ∃ c, Trip (outside E B r) x y c m ∧ d+m=(n+1)*c := by
  induction t with
  | stay => exact ⟨_,.stay _,by simp⟩
  | go e _ ih =>
    obtain ⟨a,p,eq⟩ := e
    obtain ⟨b,t,u⟩ := ih
    exact ⟨a+b,.go p t,by rw [Nat.mul_add]; omega⟩

theorem stable (D : Data E s ps vs) (test : TestPrices E B vs.length)
    (mx : inc s r x) (my : inc s r y)
    (t : Trip (reduced E B vs.length r) x y d m) :
    (vs.length+1)*B (r,y) ≤ (vs.length+1)*B (r,x)+d := by
  by_cases same : x=y
  · subst y; omega
  rcases D.sys.total mx my same with e|e
  · obtain ⟨b,k,le,lt,p⟩ := short (vs := vs) (G := reduced E B vs.length r) (by
      rintro a _ _ ⟨_,⟨_,_,g,_⟩,_⟩
      exact D.col _ (D.sys.support g.1).1) t
    obtain ⟨c,u,f⟩ := restore p
    have h := test.2 e lt u
    have a := Nat.mul_le_mul_left (vs.length+1)
      (show B (r,y)+1 ≤ B (r,x)+c from h)
    rw [Nat.mul_add _ (B (r,x)),Nat.mul_succ _ (B (r,y))] at a
    omega
  have low := orderedCost D test.1 e (k := ix E s r x) (by omega)
  have := Nat.mul_le_mul_left (vs.length+1) (Nat.le_of_lt low)
  omega

end Bridge.Clean.Hop.Cone
