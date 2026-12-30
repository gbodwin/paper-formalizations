import LayerPick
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

variable {ws pool : List W} {family : List (List W)} {d l : Nat}

variable {cs : List I} {loss : Nat}

/-- The same choices as v4, by conditional expectations. A failed
group multiplies that deletion set's weight by d. -/
theorem potential (nd : ws.Nodup) (len : ws.length=d) (space : 2*(t*l) ≤ d)
    (fit : ∀ S∈family, 16*S.length≤d) (budget : d*t ≤ 8^l) (c : cs.Nodup) :
    ∃ J : I → Nat → List W, (∀ i∈cs, Layers ws t l (J i)) ∧
      total family (fun S => d^(count cs (fun i => Fail (J i) t S))) ≤ 2^cs.length * family.length := by
  induction cs with
  | nil =>
    refine ⟨fun _ _ => [],by simp,?_⟩
    simp [count,select,Dye.const]
  | cons i cs ih =>
    obtain ⟨ne,tail⟩ := List.nodup_cons.mp c
    obtain ⟨J,q,h⟩ := ih tail
    let f := fun S => d^(count cs (fun j => Fail (J j) t S))
    obtain ⟨U,p,e⟩ := group (t:=t) (l:=l) nd (by omega) fit f
    let K := fun j => if j=i then U else J j
    have good : ∀ j∈cs, K j = J j := by
      intro j r
      have no : j≠i := fun eq => ne (eq ▸ r)
      simp [K,no]
    refine ⟨K,?_,?_⟩
    · intro j r
      rcases List.mem_cons.mp r with rfl|b'
      · simpa [K] using p
      rw [good j b']
      exact q j b'
    have bound : ∀ S∈family, d^(count (i::cs) (fun j => Fail (K j) t S)) ≤
        f S + d*(f S * flag (Fail U t S)) := by
      intro S _
      have eq : count cs (fun j => Fail (K j) t S) = count cs (fun j => Fail (J j) t S) := by
        rw [← flags,← flags]
        apply Dye.eq
        intro j b
        rw [good j b]
      rw [← flags,plus,flags,eq]
      have ui : K i=U := by simp [K]
      rw [ui]
      by_cases y : Fail U t S
      · simp only [flag,ite_eq_left y,Nat.one_add,Nat.pow_succ',Nat.mul_one]
        exact Nat.le_add_left _ _
      simp [f,flag,y]
    have small : d*total family (fun S => f S*flag (Fail U t S)) ≤ total family f := by
      apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (by decide : 0<8) (n:=l))
      rw [Nat.mul_left_comm]
      exact Nat.le_trans (Nat.mul_le_mul_left d e)
        (by rw [← Nat.mul_assoc];exact Nat.mul_le_mul_right _ budget)
    have a := mon bound
    rw [add,scale] at a
    rw [List.length_cons,Nat.pow_succ',Nat.mul_assoc]
    change total family f ≤ _ at h
    omega

theorem layerExistence (nd : ws.Nodup) (len : ws.length=d) (c : cs.Nodup) (eq : cs.length=d)
    (space : 2*(t*l) ≤ d) (budget : d*t ≤ 8^l) (sparse : 4^d < d^(loss+1)) :
    ∃ L : I → Nat → W → Prop, Disjoint L ∧ Robust cs ws L t loss ∧
      (∀ i j x, L i j x → i∈cs ∧ j<t ∧ x∈ws) ∧
      ∀ i∈cs, ∀ j, j<t → ∃ u : List W, u.Nodup ∧ u.length=l ∧ ∀ x, x∈u ↔ L i j x := by
  let B := select (sublists ws) (fun s => 16*s.length≤d)
  have size : B.length ≤ 2^d := by
    have a : B.length ≤ (sublists ws).length := sub.length_le
    rwa [enumLen,len] at a
  obtain ⟨J,q,h⟩ := potential (family:=B) nd len space (fun _ i => (sel.mp i).2) budget c
  let L := fun i j x => i∈cs ∧ j<t ∧ x∈J i j
  refine ⟨L,?_,?_,?_,?_⟩
  · rintro i a b x ⟨ci,ta,u⟩ ⟨_,tb,v⟩
    rcases Nat.lt_trichotomy a b with lt|e|gt
    · exact False.elim ((q i ci).2 _ _ lt tb x u v)
    · exact e
    exact False.elim ((q i ci).2 _ _ gt ta x v u)
  · intro S sm
    let F := select ws S
    have inB : F∈B := sel.mpr ⟨enumAll sub,by rw [←len];exact sm⟩
    have a := Time.Trace.lower (g:=fun T => d^(count cs (fun i => Fail (J i) t T))) inB
    have b : d^(count cs (fun i => Fail (J i) t F)) ≤ 4^d := by
      rw [eq] at h
      have k := Nat.le_trans (Nat.le_trans a h) (Nat.mul_le_mul_left _ size)
      rw [← Nat.mul_pow] at k
      exact k
    have r : count cs (fun i => Fail (J i) t F) ≤ loss := by
      apply Nat.le_of_not_gt
      intro lt
      have z : 0<d := by
        by_cases y : d=0
        · simp [y] at sparse
        omega
      exact Nat.not_lt.mpr b (Nat.lt_of_lt_of_le sparse (Nat.pow_le_pow_right z lt))
    apply Nat.le_trans _ r
    apply weaker
    intro i ci no
    apply Classical.byContradiction
    intro all'
    apply no
    intro j tj
    apply Classical.byContradiction
    intro bad
    apply all'
    refine ⟨j,tj,?_⟩
    intro x m
    exact sel.mpr ⟨(q i ci).1 _ tj |>.2.1 m,
      Classical.byContradiction (fun u => bad ⟨x,⟨ci,tj,m⟩,u⟩)⟩
  · rintro i j x ⟨ci,tj,u⟩
    exact ⟨ci,tj,((q i ci).1 _ tj).2.1 u⟩
  intro i ci j tj
  obtain ⟨u,_,e⟩ := (q i ci).1 j tj
  exact ⟨_,u,e,fun _ => ⟨fun a => ⟨ci,tj,a⟩,fun a => a.2.2⟩⟩


/-- Rounding choice for the layer construction. Take a large fixed
a, then d large enough in terms of a. -/
theorem scales {a : Nat} (pa : 0<a) (big : 4^a≤d)
    (nd : ws.Nodup) (len : ws.length=d) (c : cs.Nodup) (eq : cs.length=d) :
    let t := d / (2*(d.log2+1))
    ∃ L : I → Nat → W → Prop, Disjoint L ∧ Robust cs ws L t (d/a) := by
  let l := d.log2+1
  let t := d / (2*l)
  have space : 2*(t*l)≤d := by
    rw [Nat.mul_comm t,← Nat.mul_assoc]
    exact Nat.mul_div_le _ _
  have small : d*t ≤ 8^l := by
    have z : d ≤ 2^l := Nat.le_of_lt Nat.lt_log2_self
    have y : t ≤ d := Nat.div_le_self _ _
    apply Nat.le_trans (Nat.mul_le_mul z (Nat.le_trans y z))
    rw [← Nat.mul_pow]
    exact Nat.pow_le_pow_left (by decide) l
  have g : 4^d < d^(d/a+1) := by
    have j := Nat.pow_lt_pow_right (by decide : 1<4) (Nat.lt_mul_div_succ d pa)
    rw [Nat.pow_mul] at j
    exact Nat.lt_of_lt_of_le j (Nat.pow_le_pow_left big _)
  obtain ⟨L,b,r,_⟩ := layerExistence nd len c eq space small g
  exact ⟨L,b,r⟩
end Cut
end Bridge.Clean.Offline
