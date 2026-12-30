import ForcedHop
set_option autoImplicit false
namespace Bridge.Clean.Hop
open Dye
variable {P V : Type} {s : Rows P V} {E : Edge P V} {A : P → P → Prop}
  {ps : List P} {vs : List V} {n p k T m L H i j c : Nat} {r q a : P} {x y z : V}

/-- No rounding and no bound on shortcut prices. Use the natural embedding
and addition on the price domain, with its usual order. -/
structure Prices (R : Type) where
  ofNat : Nat → R
  add : R → R → R
  le : R → R → Prop
  plus : ∀ a b, add (ofNat a) (ofNat b) = ofNat (a+b)
  reflect : ∀ a b, le (ofNat a) (ofNat b) → a ≤ b

variable {R : Type} {u : Prices R} {G : Graph V} {S : List (V × V)}
  {K : V → V → R → Prop} {c' : R}

inductive WalkCost (u : Prices R) (K : V → V → R → Prop) : V → V → R → Nat → Prop
| stay (x : V) : WalkCost u K x x (u.ofNat 0) 0
| go {x y z : V} {c d : R} {m : Nat} :
    K x y c → WalkCost u K y z d m → WalkCost u K x z (u.add c d) (m+1)

def embed (u : Prices R) (G : Graph V) (x y : V) (c : R) :=
  ∃ b, G x y b ∧ c = u.ofNat b

def Least (u : Prices R) (K : V → V → R → Prop) (x y : V) (c : R) :=
  (∃ m, WalkCost u K x y c m) ∧
    ∀ ⦃b m⦄, WalkCost u K x y b m → u.le c b

def ExactOn (u : Prices R) (G : Graph V) (p H : Nat) :=
  ∃ (S : List (V × V)) (K : V → V → R → Prop), S.length ≤ p ∧
    (∀ ⦃x y c⦄, K x y c → (x,y) ∈ S ∧ Least u (embed u G) x y c) ∧
    ∀ ⦃x y⦄, (∃ b m, WalkCost u (embed u G) x y b m) →
      ∃ c m, m ≤ H ∧ Least u (embed u G) x y c ∧
      WalkCost u (fun a b d => embed u G a b d ∨ K a b d) x y c m

theorem encode (u : Prices R) (t : Trip G x y c m) :
    WalkCost u (embed u G) x y (u.ofNat c) m := by
  induction t with
  | stay => exact .stay _
  | go e _ h => rw [← u.plus]; exact .go ⟨_,e,rfl⟩ h

theorem decode (t : WalkCost u K x y c' m)
    (back : ∀ ⦃x y a⦄, K x y a → embed u G x y a) :
    ∃ c, Trip G x y c m ∧ c'=u.ofNat c := by
  induction t with
  | stay => exact ⟨_,.stay _,rfl⟩
  | go e _ h =>
    obtain ⟨a,g,rfl⟩ := back e
    obtain ⟨b,t,rfl⟩ := h
    exact ⟨_,.go g t,u.plus a b⟩

theorem exactReduction (u : Prices R)
    (universal : ∀ (V : Type) (vs : List V) (G : Graph V),
      vs.Nodup → vs.length=n → Valid G vs → ExactOn u G p H) :
    EH n p H := by
  intro V vs G nd size validG
  obtain ⟨S,K,le,skip,exactH⟩ := universal V vs G nd size validG
  refine ⟨S,le,?_⟩
  intro x y c m t
  obtain ⟨b,l,hl,opt,g⟩ := exactH (x := x) (y := y) ⟨_,_,encode u t⟩
  have back : ∀ ⦃x y a⦄, embed u G x y a ∨ K x y a → embed u (boost G S) x y a := by
    rintro x y a (⟨c,e,rfl⟩|k)
    · exact ⟨_,.inl e,rfl⟩
    obtain ⟨mem,⟨m,w⟩,_⟩ := skip k
    obtain ⟨c,z,eq⟩ := decode (G := G) w (fun _ _ _ h => h)
    exact ⟨_,.inr ⟨mem,m,z⟩,eq⟩
  obtain ⟨d,w,eq⟩ := decode g back
  have h := opt.2 (encode u t)
  rw [eq] at h
  exact ⟨d,l,u.reflect _ _ h,hl,w⟩

end Bridge.Clean.Hop
