import SteinerFlow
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

variable {cs : List I} {pool : List (I × V)} {p q : P} {m M k : Nat}

def Fits (ps : List P) (cs : List I) (m M : Nat) (f : P → I) :=
  (∀ p∈ps, f p∈cs) ∧ ∀ i∈cs, m ≤ mass ps f i ∧ mass ps f i ≤ M

noncomputable def trade (f : P → I) (p q r : P) : I :=
  if r=p then f q else if r=q then f p else f r

theorem tradeMass (nd : ps.Nodup) (ip : p∈ps) (iq : q∈ps) (f : P → I) (i : I) :
    mass ps (trade f p q) i = mass ps f i := by
  have u : ∀ r∈ps, flag (trade f p q r=i) + (flag (r=p)*flag (f p=i)+flag (r=q)*flag (f q=i)) =
      flag (f r=i) + (flag (r=p)*flag (f q=i)+flag (r=q)*flag (f p=i)) := by
    intro r _
    by_cases a : r=p <;> by_cases b : r=q <;> simp [trade,flag,a,b] <;> subst_vars <;> simp_all <;> omega
  have g := Dye.eq u
  rw [add,add,add,add,onlyOne ip nd,onlyOne iq nd,onlyOne ip nd,onlyOne iq nd,flags,flags] at g
  unfold mass
  omega

theorem tradeFits (nd : ps.Nodup) (ip : p∈ps) (iq : q∈ps) (a : Fits ps cs m M color) :
    Fits ps cs m M (trade color p q) := by
  constructor
  · intro r i
    unfold trade
    split
    · exact a.1 _ iq
    split
    · exact a.1 _ ip
    exact a.1 _ i
  intro i j
  rw [tradeMass nd ip iq]
  exact a.2 i j

def Seen (s : Rows P V) (f : P → I) (z : I × V) := ∃ r, f r=z.1 ∧ inc s r z.2

def Sole (s : Rows P V) (f : P → I) (z : I × V) (r : P) :=
  Seen s f z ∧ ∀ b, f b=z.1 → inc s b z.2 → b=r

def Gain (s : Rows P V) (f : P → I) (z : I × V) (p q : P) :=
  ¬Seen s f z ∧ inc s p z.2 ∧ f q=z.1

theorem point (s : Rows P V) (f : P → I) (p q : P) (z : I × V) :
    flag (Seen s f z) + flag (Gain s f z p q) ≤ flag (Seen s (trade f p q) z) +
      (flag (Sole s f z p) + flag (Sole s f z q)) := by
  by_cases a : Seen s f z
  · have g : ¬Gain s f z p q := fun b => b.1 a
    by_cases b : Seen s (trade f p q) z
    · simp [flag,a,b,g]
    have changed : ∀ r, f r=z.1 → inc s r z.2 → p=r ∨ q=r := by
      intro r h i
      by_cases eq : p=r
      · exact .inl eq
      by_cases eq' : q=r
      · exact .inr eq'
      exact False.elim (b ⟨r,by simp [trade,Ne.symm eq,Ne.symm eq',h],i⟩)
    by_cases h : f p=z.1 ∧ inc s p z.2
    · have u : Sole s f z p := by
        refine ⟨a,?_⟩
        intro r i j
        rcases changed r i j with e|e
        · exact e.symm
        subst r
        exact False.elim (b ⟨p,by simp [trade,i],h.2⟩)
      simp [flag,a,u,g];omega
    have u : Sole s f z q := by
      refine ⟨a,?_⟩
      intro r i j
      rcases changed r i j with e|e
      · subst r;exact False.elim (h ⟨i,j⟩)
      exact e.symm
    simp [flag,a,u,g];omega
  by_cases y : Gain s f z p q
  · have b : Seen s (trade f p q) z := ⟨p,by simp [trade,y.2.2],y.2.1⟩
    simp [flag,a,b,y]
  simp [flag,a,y]

theorem soleCount (nd : ps.Nodup) (s : Rows P V) (f : P → I) (z : I × V) :
    count ps (Sole s f z) ≤ flag (Seen s f z) := by
  by_cases h : Seen s f z
  · obtain ⟨r,i,j⟩ := h
    have e : Seen s f z := ⟨r,i,j⟩
    simp only [flag,ite_eq_left e]
    change _ ≤ [()].length
    apply cardMap (f:=fun _ => ()) (sub.nodup nd) _ (by simp)
    exact fun _ a _ b _ => ((sel.mp a).2.2 r i j).symm.trans ((sel.mp b).2.2 r i j)
  rw [← flags]
  have k : ∀ x∈ps, flag (Sole s f z x) = 0 := by
    intro x _
    have a : ¬Sole s f z x := fun b => h b.1
    simp [flag,a]
  rw [Dye.eq k,Dye.const,Nat.mul_zero]
  exact Nat.zero_le _


theorem rowGain (a : Fits ps cs m M color) {z : I × V} (iz : z.1∈cs)
    (d : k ≤ count ps (fun q => inc s q z.2)) :
    k*m*flag (¬Seen s color z) ≤ total ps (fun p => total ps (fun q => flag (Gain s color z p q))) := by
  by_cases h : Seen s color z
  · simp [flag,h]
  have e : ∀ p∈ps, flag (inc s p z.2)*m ≤ total ps (fun q => flag (Gain s color z p q)) := by
    intro p _
    by_cases i : inc s p z.2
    · simp only [flag,ite_eq_left i,Nat.one_mul]
      apply Nat.le_trans (a.2 _ iz).1
      unfold mass
      rw [← flags]
      apply mon
      intro q _
      by_cases e : color q=z.1 <;> simp [flag,Gain,h,i,e]
    simp [flag,i]
  have v := mon e
  rw [Time.Trace.scaleR,flags] at v
  rw [show flag (¬ Seen s color z)=1 by simp [flag,h],Nat.mul_one]
  exact Nat.le_trans (Nat.mul_le_mul_right _ d) v

theorem summation {X Y : Type} (l : List X) (b : List Y) (g : X → Y → Y → Nat) :
    total b (fun p => total b (fun q => total l (fun z => g z p q))) =
      total l (fun z => total b (fun p => total b (fun q => g z p q))) := by
  rw [swap l b]
  apply Dye.eq
  intro p _
  rw [swap]

theorem exchange (nd : ps.Nodup) (a : Fits ps cs m M color)
    (ic : ∀ z∈pool, z.1∈cs) (deg : ∀ z∈pool, k≤count ps (fun r => inc s r z.2))
    (best : ∀ f, Fits ps cs m M f → count pool (Seen s f) ≤ count pool (Seen s color)) :
    k*m*count pool (fun z => ¬Seen s color z) ≤
      2*ps.length*count pool (Seen s color) := by
  let fee := fun p => count pool (fun z => Sole s color z p)
  have loss : total ps fee ≤ count pool (Seen s color) := by
    have eq : ∀ p∈ps, fee p = total pool (fun z => flag (Sole s color z p)) :=
      fun _ _ => (flags _ _).symm
    rw [Dye.eq eq,swap]
    rw [← flags]
    apply mon
    intro z _
    rw [flags]
    exact soleCount nd _ _ _
  have step : ∀ p∈ps, ∀ q∈ps, total pool (fun z => flag (Gain s color z p q)) ≤ fee p + fee q := by
    intro p ip q iq
    have r := mon (s:=pool) (fun z _ => point s color p q z)
    rw [add,add,add,flags,flags,flags,flags,flags] at r
    have h := best _ (tradeFits nd ip iq a)
    unfold fee
    rw [flags]
    omega
  have hi := mon (s:=ps) (fun p ip => mon (step p ip))
  rw [summation pool ps (fun z p q => flag (Gain s color z p q))] at hi
  have lo := mon (s:=pool) (fun z i => rowGain a (ic z i) (deg z i))
  rw [scale,flags] at lo
  have t := Nat.le_trans lo hi
  have cost : total ps (fun p => total ps (fun q => fee p + fee q)) =
      ps.length * total ps fee + ps.length * total ps fee := by
    simp only [add,Dye.const,scale]
  rw [cost] at t
  rw [Nat.mul_assoc 2]
  have := Nat.mul_le_mul_left ps.length loss
  omega

theorem balanced (nd : ps.Nodup) (a : Fits ps cs m M color) (s : Rows P V)
    (ic : ∀ z∈pool, z.1∈cs) (deg : ∀ z∈pool, k≤count ps (fun r => inc s r z.2)) :
    ∃ f, Fits ps cs m M f ∧ k*m*pool.length ≤ (k*m+2*ps.length)*count pool (Seen s f) := by
  let R := fun n => ∃ f, Fits ps cs m M f ∧ count pool (Seen s f)=n
  obtain ⟨_,⟨f,b,rfl⟩,_,h⟩ := boundedMax R pool.length ⟨_,⟨_,a,rfl⟩,sub.length_le⟩
  have r := exchange nd b ic deg (fun _ x => h _ ⟨_,x,rfl⟩ sub.length_le)
  exact ⟨f,b,by
    rw [← part pool (Seen s f),Nat.mul_add,Nat.add_mul]
    exact Nat.add_le_add_left r _⟩
end Cut
end Bridge.Clean.Offline
