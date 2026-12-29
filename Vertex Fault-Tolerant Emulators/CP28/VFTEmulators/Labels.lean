import VFTEmulators.Intervals
namespace VFTEmulators.Inter
open Finset Live
open scoped Classical
noncomputable section
variable {V B : Type} {S : Graph V} {k : ℕ}
  (D : View B S k) {u j : ℕ} {p l r : Word B} {e : Sym2 B} {a : Tag S k}

theorem uniquePos : Set.InjOn (fun a : Tag S k => a.1) ↑(marks D u p) := by
  intro a ha b hb eq
  obtain ⟨x,g,y,h,_,m,i,f⟩ := occurrence D ha
  obtain ⟨x',g',y',h',_,m',i',f'⟩ := occurrence D hb
  have z : a.1 = b.1 := eq
  rw [z] at i f
  have same := List.append_inj_right' (h.symm.trans h') (by simp; omega)
  cases (List.cons.inj same).1
  exact Prod.ext z (Prod.ext (Subtype.ext (m.symm.trans m')) (f.trans f'.symm))

theorem markSize (u : ℕ) (p : Word B) : (marks D u p).card ≤ k := by
  simpa using card_le_card_of_injOn _ (fun _ _ => mem_univ _) (uniquePos D (u := u) (p := p))

theorem moreLeft (h : a ∈ marks D u (l ++ e::r)) (gt : u+r.length < a.1.val) :
    a ∈ marks D (u+r.length+1) l := by
  obtain ⟨x,g,y,eq,m,n,i,f⟩ := occurrence D h
  rcases List.append_eq_append_iff.mp eq with ⟨w,_,q⟩|⟨w,s,q⟩
  · have t := congrArg List.length q
    simp only [List.length_cons,List.length_append] at t
    omega
  cases w with
  | nil => have t := congrArg List.length q; simp at t;omega
  | cons z w =>
    obtain ⟨rfl,rfl⟩ := List.cons.inj q
    change a.1.val = u + (w ++ e::r).length at i
    rw [List.length_append,List.length_cons] at i
    exact mem_filter.mpr ⟨mem_univ _,x,g,w,s,m,n,by omega,f⟩

def scale (k r L : ℕ) := 32*k*Record.rate k r L
def Q (A f u j : ℕ) := A^j * f^((u+j)/2-u/2)
def density (f r L : ℕ) (s : Finset (Tag S k)) :=
  (8*k)^s.card * ∏ x ∈ s, Record.cost f r L x

theorem splitQ (f R L u m n : ℕ) (a : Tag S k)
    (pos : a.1.val = u+n) (phase : a.2.2 = role a.1.val) :
    Q (scale k R L) f u (m+(n+1)) =
      4*(8*k*Record.cost f R L a)*Q (scale k R L) f (u+n+1) m * Q (scale k R L) f u n := by
  have slots : (u+(m+(n+1)))/2-u/2 =
      (if (u+n)%2=1 then 1 else 0) + ((u+n+1+m)/2-(u+n+1)/2) + ((u+n)/2-u/2) := by
    split <;> omega
  unfold Q Record.cost role at *
  rw [slots,pow_add,pow_add f,pow_add (scale k R L),pow_succ,phase,pos]
  by_cases h : (u+n)%2 = 1 <;> simp [h,scale] <;> ring

variable [DecidableEq V] [DecidableEq B]
def group (K : Word B → Prop) (u j : ℕ) (uv : V × V) (s : Finset (Tag S k))
    [Fintype B] :=
  (wordsOf B j).filter fun p => Seg D K u p ∧ endsAt D.G D.π p uv ∧ s ⊆ marks D u p

variable [Fintype B] {K : Word B → Prop} {uv : V × V} {s : Finset (Tag S k)}
theorem group_iff : p ∈ group D K u j uv s ↔
    p.length = j ∧ Seg D K u p ∧ endsAt D.G D.π p uv ∧ s ⊆ marks D u p := by
  simp only [group,mem_filter,word_mem]
end
end VFTEmulators.Inter
