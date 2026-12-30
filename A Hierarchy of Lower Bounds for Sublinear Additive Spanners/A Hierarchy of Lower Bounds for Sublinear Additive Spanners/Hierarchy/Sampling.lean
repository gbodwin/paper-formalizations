import Hierarchy.Forest
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.BigOperators
set_option autoImplicit false
namespace Hierarchy.Upper
open scoped Classical
noncomputable section
variable {V : Type} [Fintype V] {G : Graph V} {E D : Edges V}
variable {A B : Set V} {x y z : V} {n γ i : ℕ}

namespace Sampling
open Fintype
variable {T : Finset V} {m : ℕ}

def draw (f : Fin m → T) : Finset V := Finset.univ.image (fun i => (f i).val)

def insert (f : Fin m → T) (y : T) (j : Fin (m+1)) : Fin (m+1) → T :=
  fun k => Fin.cons (α := fun _ => T) y f (Equiv.swap j 0 k)

omit [Fintype V] in
theorem at_j (f : Fin m → T) (y : T) (j : Fin (m+1)) : insert f y j j = y := by
  simp [insert]

omit [Fintype V] in
theorem other (f : Fin m → T) (y : T) (j k : Fin (m+1)) (h : k ≠ j) :
    (insert f y j k).val ∈ draw f := by
  have hne : Equiv.swap j 0 k ≠ 0 := by simp [Equiv.swap_apply_eq_iff,h]
  obtain ⟨a,e⟩ := Fin.exists_succ_eq_of_ne_zero hne
  unfold insert draw
  rw [← e,Fin.cons_succ]
  exact Finset.mem_image.mpr ⟨a,Finset.mem_univ _,rfl⟩

omit [Fintype V] in
theorem recover {f g : Fin m → T} {y z : T} {j : Fin (m+1)}
    (eq : insert f y j = insert g z j) : f = g ∧ y = z := by
  constructor
  · funext k
    have := congrFun eq (Equiv.swap j 0 k.succ)
    simpa [insert] using this
  · simpa [at_j] using congrFun eq j

theorem pairmem {p : V × V} (h : p ∈ pairs G A B) :
    p.1 ∈ A ∧ p.2 ∈ A ∧ ∃ n, Near G p.1 p.2 n ∧ ¬Access G B n p.1 :=
  (Finset.mem_filter.mp h).2

theorem mem {f : Fin m → T} {p : V × V} (h : p ∈ pairs G T (draw f)) :
    p.1 ∈ T ∧ p.2 ∈ T ∧ ∃ n, Near G p.1 p.2 n ∧ ¬Access G (draw f) n p.1 :=
  pairmem h

theorem inject {G : Graph V} {f g : Fin m → T} {x y w z : V}
    (a : (x,y) ∈ pairs G T (draw f)) (b : (w,z) ∈ pairs G T (draw g))
    {j k : Fin (m+1)} (h : x = w)
    (eq : insert f ⟨y,(mem a).2.1⟩ j = insert g ⟨z,(mem b).2.1⟩ k) :
    f = g ∧ y = z ∧ j = k := by
  subst w
  by_cases e : j = k
  · subst k
    obtain ⟨r,s⟩ := recover eq
    exact ⟨r,congrArg Subtype.val s,rfl⟩
  obtain ⟨n,l,hl⟩ := (mem a).2.2
  obtain ⟨m,r,hr⟩ := (mem b).2.2
  rcases le_total n m with l'|r'
  · have := other g ⟨z,(mem b).2.1⟩ k j e
    rw [← eq,at_j] at this
    exact (hr ⟨y,this,l.weaken l'⟩).elim
  · have := other f ⟨y,(mem a).2.1⟩ j k (Ne.symm e)
    rw [eq,at_j] at this
    exact (hl ⟨z,this,r.weaken r'⟩).elim

theorem total (G : Graph V) (T : Finset V) (m : ℕ) :
    (∑ f : Fin m → T, (pairs G T (draw f)).card*(m+1)) ≤
      card (Fin m → T)*T.card^2 := by
  let Z := Σ f : Fin m → T, (pairs G T (draw f)) × Fin (m+1)
  let code : Z → T × (Fin (m+1) → T) :=
    fun ⟨f,p,j⟩ => (⟨p.val.1,(mem p.property).1⟩,insert f ⟨p.val.2,(mem p.property).2.1⟩ j)
  have hi : Function.Injective code := by
    rintro ⟨f,⟨⟨x,y⟩,a⟩,j⟩ ⟨g,⟨⟨w,z⟩,b⟩,k⟩ e
    have he : x = w := congrArg (fun s => s.1.val) e
    obtain ⟨rfl,rfl,rfl⟩ := inject a b (j := j) (k := k) he (congrArg Prod.snd e)
    subst w
    rfl
  have hc := Fintype.card_le_of_injective code hi
  simp only [Z,card_sigma,card_prod,card_coe,card_fun,card_fin] at hc ⊢
  exact hc.trans (le_of_eq (by ring))

theorem select (G : Graph V) (T : Finset V) (m : ℕ) :
    ∃ U : Finset V, U ⊆ T ∧ U.card ≤ m ∧ (pairs G T U).card*(m+1) ≤ T.card^2 := by
  by_cases ht : T.Nonempty
  · have : Nonempty T := ht.to_subtype
    have he : ∃ f : Fin m → T, (pairs G T (draw f)).card*(m+1) ≤ T.card^2 := by
      by_contra! bad
      have h := Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty (α := Fin m → T))
        (fun i _ => bad i)
      exact (total G T m).not_gt (by simpa using h)
    obtain ⟨f,hf⟩ := he
    refine ⟨draw f,?_,Finset.card_image_le.trans (by simp),hf⟩
    intro x hx
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hx
    exact (f j).property
  · rw [Finset.not_nonempty_iff_eq_empty.mp ht]
    refine ⟨∅,by simp,by simp,?_⟩
    simp [pairs]
end Sampling
end
end Hierarchy.Upper
