import WeightedFinal
set_option autoImplicit false
namespace Bridge.Clean.Matching
open scoped Classical
variable {X P : Type} {l t : List X} {f g h : X → Nat} {n m p T k : Nat} {i j : X}

def touches (f g : X → Nat) (i : X) (x : Nat) := f i=x ∨ g i=x

/-- A simple graph on [n] with at most n induced matching classes. -/
structure Graph (n : Nat) (t : List X) (f g h : X → Nat) : Prop where
  nd : t.Nodup
  vertices : ∀ i∈t, f i<n ∧ g i<n ∧ h i<n
  simple : ∀ i∈t, f i≠g i
  induced : ∀ i∈t, ∀ j∈t, ∀ q∈t, h i=h j →
    touches f g i (f q) → touches f g j (g q) → i=q ∧ j=q

def Realized (n m : Nat) := ∃ (X : Type) (t : List X) (f g h : X → Nat),
    t.length=m ∧ Graph n t f g h

theorem pickBlock {ps : List P} {u : X → P} (inside : ∀ i∈t, u i∈ps)
    (cap : ps.length≤k*m) :
    ∃ b : List P, ∃ l : List X, b.length≤m ∧ l.Sublist t ∧
      (∀ i∈l, u i∈b) ∧ t.length≤k*l.length := by
  induction k generalizing ps t with
  | zero =>
    have e := List.eq_nil_of_length_eq_zero (by simpa using cap : ps.length=0)
    subst ps
    cases t with
    | nil => exact ⟨[],[],by simp⟩
    | cons i t => exact False.elim (List.not_mem_nil (inside i (.head _)))
  | succ k ih =>
    let a := ps.take m
    let s := select t (fun i => u i∈a)
    let v := select t (fun i => u i∉a)
    have len : s.length+v.length=t.length := part t _
    rw [Nat.succ_mul] at cap
    have rest : ∀ i∈v, u i∈ps.drop m := by
      intro i j
      have r := inside _ (sel.mp j).1
      rw [← List.take_append_drop m ps] at r
      exact (List.mem_append.mp r).resolve_left (sel.mp j).2
    obtain ⟨b,l,w,z,c,e⟩ := ih rest (by rw [List.length_drop];omega)
    by_cases big : l.length≤s.length
    · refine ⟨a,s,by simp [a];omega,sub,fun _ j => (sel.mp j).2,?_⟩
      rw [Nat.succ_mul]
      have := Nat.mul_le_mul_left k big
      omega
    exact ⟨b,l,w,z.trans sub,c,by rw [Nat.succ_mul];omega⟩

def split (f g : X → Nat) (c : Nat → Bool) (i : X) := c (f i)≠c (g i)
def paint (c : Nat → Bool) (n : Nat) (b : Bool) (x : Nat) := if x=n then b else c x

theorem extend (c : Nat → Bool) (u : ∀ i∈t, f i≠g i) (n : Nat) :
    count t (split f g (paint c n true)) + count t (split f g (paint c n false)) =
    2*count (select t (fun i => ¬touches f g i n)) (split f g c) +
    count t (fun i => touches f g i n) := by
  induction t with
  | nil => rfl
  | cons i t ih =>
    have z := ih (fun _ j => u _ (.tail _ j))
    have ne := u i (.head _)
    by_cases a : f i=n
    · have b : g i≠n := fun eq => ne (a.trans eq.symm)
      cases e : c (g i) <;>
        simp [count,select,split,paint,touches,a,b,e] at z ⊢ <;> omega
    by_cases b : g i=n
    · cases e : c (f i) <;>
        simp [count,select,split,paint,touches,a,b,e] at z ⊢ <;> omega
    by_cases e : c (f i)=c (g i) <;>
      simp [count,select,split,paint,touches,a,b,e] at z ⊢ <;> omega

theorem cut (u : ∀ i∈t, f i≠g i) (v : ∀ i∈t, f i<n ∧ g i<n) :
    ∃ c : Nat → Bool, t.length≤2*count t (split f g c) := by
  induction n generalizing t with
  | zero =>
    cases t with
    | nil => exact ⟨fun _ => false,by simp⟩
    | cons i t => exact False.elim (Nat.not_lt_zero _ (v i (.head _)).1)
  | succ n ih =>
    let l := select t (fun i => ¬touches f g i n)
    have a : ∀ i∈l, f i<n ∧ g i<n := by
      intro i j
      obtain ⟨x,y⟩ := sel.mp j
      have q := v i x
      unfold touches at y
      omega
    obtain ⟨c,j⟩ := ih (fun i m => u i (sel.mp m).1) a
    have z := extend c u n
    have eq := part t (fun i => touches f g i n)
    change count _ _ + l.length = _ at eq
    change _ + _ = 2*count l _ + _ at z
    change l.length≤2*count l _ at j
    by_cases b : t.length≤2*count t (split f g (paint c n true))
    · exact ⟨_,b⟩
    exact ⟨paint c n false,by omega⟩
end Bridge.Clean.Matching
