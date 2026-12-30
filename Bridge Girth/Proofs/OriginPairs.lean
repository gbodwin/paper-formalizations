import OriginPaint
set_option autoImplicit false
namespace Bridge.Clean.Origin
open Dye
variable {P V X : Type} {s t : Rows P V} {E : Edge P V} {A : P → P → Prop}
  {ps : List P} {vs xs : List V} {p n T k h D : Nat} {x y z : P × V}

def precedes (E : Edge P V) (x y : P × V) :=
  x.1=y.1 ∧ (x=y ∨ E x.1 x.2 y.2)

noncomputable def before (E : Edge P V) (s : Rows P V) (y : P × V) :=
  select s (fun x => precedes E x y)

def kept (E : Edge P V) (s : Rows P V) (f : V → Nat) (y : P × V) :=
  ∃ x ∈ before E s y, sole s f x

theorem pairs (d : Data E s ps vs) (lo : ∀ y∈s, h ≤ 256*mass s Prod.fst y.1) :
    h*s.length ≤ 512*total s (fun y => (before E s y).length) := by
  let F := fun y x => flag (precedes E x y)
  have bound : ∀ y∈s, h ≤ 256*(total s (F y) + total s (fun x => F x y)) := by
    intro y m
    apply Nat.le_trans (lo y m)
    apply Nat.mul_le_mul_left
    unfold mass
    rw [←flags,← Dye.add]
    apply mon
    intro x n
    by_cases e : x.1=y.1
    · have u : precedes E x y ∨ precedes E y x := by
        by_cases a : x.2=y.2
        · exact .inl ⟨e,.inl (Prod.ext e a)⟩
        have i : inc s x.1 y.2 := by rw [e]; exact m
        rcases d.sys.total (show inc s x.1 x.2 from n) i a with b|b
        · exact .inl ⟨e,.inr b⟩
        · exact .inr ⟨e.symm,.inr (by rw [←e];exact b)⟩
      rcases u with u|u <;> simp [e,F,flag,u]
    simp [flag,e]
  have a := mon bound
  rw [Dye.const,scale,Dye.add,swap s s (fun y x => F x y),Nat.mul_comm] at a
  have eqn : (fun y => total s (F y)) = (fun y => (before E s y).length) := by
    funext y; unfold F; rw [flags];rfl
  rw [eqn] at a
  omega

theorem ticket (d : Data E s ps vs) (ph : 0<h)
    (cap : ∀ x∈s, 2*mass s Prod.fst x.1 ≤ h) (y : P × V) :
    h^vs.length*(before E s y).length ≤
      2*(h*sumD h vs (fun f => flag (kept E s f y))) := by
  have a := mon (s:=before E s y) (fun x m =>
    oneMark d ph (sel.mp m).1 (cap x (sel.mp m).1))
  rw [Dye.const,scale,scale,←sSwap,Nat.mul_comm] at a
  apply Nat.le_trans a
  apply Nat.mul_le_mul_left
  apply Nat.mul_le_mul_left
  apply sMon
  intro f
  rw [flags]
  by_cases u : kept E s f y
  · obtain ⟨z,n,v⟩ := (show kept E s f y from u)
    rw [show flag (kept E s f y)=1 by simp [flag,u]]
    have nd : (select (before E s y) (sole s f)).Nodup := sub.nodup (sub.nodup d.nd)
    apply nd.length_le_of_subset (l₂:=[z])
    intro x m
    have b := sel.mp (sel.mp m).1
    exact List.mem_singleton.mpr (v.2 x b.1
      (b.2.1.trans (sel.mp n).2.1.symm) (sel.mp m).2.1)
  have z : select (before E s y) (sole s f) = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro x m
    exact u ⟨x,sel.mp m⟩
  simp [count,z]

theorem average (d : Data E s ps vs) (ph : 0<h)
    (lo : ∀ y∈s, h ≤ 256*mass s Prod.fst y.1)
    (cap : ∀ x∈s, 2*mass s Prod.fst x.1 ≤ h) :
    h^vs.length*s.length ≤ 1024*sumD h vs (fun f => count s (kept E s f)) := by
  have a := mon (s:=s) (fun y _ => ticket d ph cap y)
  rw [scale,scale,scale,←sSwap] at a
  simp only [flags] at a
  have b := Nat.mul_le_mul_left (h^vs.length) (pairs d lo)
  rw [Nat.mul_left_comm _ h,Nat.mul_left_comm _ 512] at b
  apply Nat.le_of_mul_le_mul_left _ ph
  rw [Nat.mul_left_comm h 1024]
  omega
end Bridge.Clean.Origin
