import ReachabilityPreservers.Unfolding

namespace ReachabilityPreservers.MDGC
open Finset Density
variable {V : Type*} [LinearOrder V] {t : Tree V} {h : ℕ} {G : Graph V}

theorem nonneg_load {p : ℚ} (hp : 0 ≤ p) (m : nested p t) (g : Label V) : 0 ≤ load g p t := by
  induction t generalizing p with
  | nil => exact le_rfl
  | leaf u => simp only [load]; split <;> first | assumption | exact le_rfl
  | gate E q a ih => exact ih m.1 m.2.2
  | fork a b i j => exact le_min hp (add_nonneg (i hp m.1) (j hp m.2))

omit [LinearOrder V] in
theorem blank (t : Tree V) : ∃ u, shape u = shape t ∧ nested 1 u ∧ bill u = 0 := by
  have step (t : Tree V) : ∀ p : ℚ, 0 ≤ p → shape (put 0 t) = shape t ∧ nested p (put 0 t) ∧
      bill (put 0 t) = 0 := by
    induction t with
    | nil | leaf => exact fun _ _ => ⟨rfl,trivial,rfl⟩
    | gate E q a ih =>
      intro p hp
      obtain ⟨x,y,z⟩ := ih 0 le_rfl
      simp only [put,shape,bill,nested,zero_mul,x,y,z,add_zero,le_refl,hp,and_self]
    | fork a b i j =>
      intro p hp
      obtain ⟨x,y,z⟩ := i p hp
      obtain ⟨l,m,n⟩ := j p hp
      simp only [put,shape,bill,nested,x,y,z,l,m,n,add_zero,and_self]
  exact ⟨_,step t 1 zero_le_one⟩

omit [LinearOrder V] in
theorem shape_branches (vs : List V) (a b : V → Tree V) (e : ∀ v, shape (a v) = b v) :
    shape (branches a vs) = branches b vs := by
  induction vs <;> simp only [branches,shape, *]

theorem assemble (vs : List V) (a : V → Tree V) (c : V → ℕ) (nd : vs.Nodup)
    (ok : ∀ v, nested 1 (a v)) (paid : ∀ v, bill (a v) ≤ c v) :
    nested 1 (branches a vs) ∧ bill (branches a vs) ≤ ↑(∑ v ∈ vs.toFinset, c v) ∧
    ∀ v ∈ vs, ∀ g, 1 ≤ load g 1 (a v) → 1 ≤ load g 1 (branches a vs) := by
  induction vs with
  | nil => simp [branches,bill,nested]
  | cons v vs ih =>
    obtain ⟨ne,nd⟩ := List.nodup_cons.mp nd
    obtain ⟨x,y,z⟩ := ih nd
    refine ⟨⟨ok v,x⟩,?_,?_⟩
    · rw [branches,bill,List.toFinset_cons,sum_insert (by simpa),Nat.cast_add]
      exact add_le_add (paid _) y
    intro w m g l
    apply le_min le_rfl
    rcases List.mem_cons.mp m with rfl|u
    · exact l.trans (le_add_of_nonneg_right (nonneg_load zero_le_one x g))
    exact (z w u g l).trans (le_add_of_nonneg_left (nonneg_load zero_le_one (ok _) g))

variable [Fintype V]

theorem fixed (G : Graph V) (d : Bool) (s : V) (h : ℕ) :
    shape (half G d h s) = half G d h s := by
  induction h generalizing s with
  | zero => rfl
  | succ i ih =>
    rw [half]
    apply shape_branches
    intro v
    simp only [join]
    split <;> simp only [shape,ih]

/-- Height reduction is isolated as a pure metric condition. Each used child
is reached by a bounded-length shortcut and pays for its own descendants. -/
def Short (G : Graph V) (d : Bool) : ℕ → V → (V → Prop) → ℕ → Prop
  | 0, s, T, _ => ∀ v, T v → v = s
  | i+1, s, T, B => ∃ (U : V → V → Prop) (c : V → ℕ),
      (∑ v, c v) ≤ B ∧ (∀ w, T w → ∃ v, U v w) ∧
      ∀ v, (∃ w, U v w) → ∃ l b, l ≤ Fintype.card V ∧ l+b ≤ c v ∧
        (if d then v ∈ layer G s l else s ∈ layer G v l) ∧ Short G d i v (U v) b

theorem embed {d : Bool} {s : V} {T : V → Prop} {B : ℕ} (a : Short G d h s T B) :
    ∃ u, shape u = half G d h s ∧ nested 1 u ∧ bill u ≤ B ∧ ∀ w, T w → 1 ≤ load (d,w) 1 u := by
  induction h generalizing s T B with
  | zero =>
    refine ⟨.leaf (d,s),rfl,trivial,Nat.cast_nonneg _,fun w m => ?_⟩
    rw [show w = s from a w m]
    simp [load]
  | succ i ih =>
    obtain ⟨U,c,budget,cover,step⟩ := a
    have each (v : V) : ∃ u, shape u = join G d s v (half G d i v) ∧ nested 1 u ∧
        bill u ≤ c v ∧ ∀ w, U v w → 1 ≤ load (d,w) 1 u := by
      by_cases m : ∃ w, U v w
      · obtain ⟨l,b,n,f,path,y⟩ := step v m
        obtain ⟨t,e,z,k,j⟩ := ih y
        have link : ∃ E, (if d then arc G s v (Fintype.card V) else arc G v s (Fintype.card V))
            = some E ∧ E.card ≤ l := by
          cases d <;> exact exists_arc n path
        obtain ⟨E,r,p⟩ := link
        refine ⟨.gate E 1 t,by simp only [shape,e,join,r],⟨zero_le_one,le_rfl,z⟩,?_,j⟩
        rw [bill,one_mul]
        exact (add_le_add (Nat.cast_le.mpr p) k).trans (by exact_mod_cast f)
      obtain ⟨u,e,y,z⟩ := blank (join G d s v (half G d i v))
      refine ⟨u,e.trans ?_,y,z.le.trans (Nat.cast_nonneg _),fun w x => (m ⟨w,x⟩).elim⟩
      simp only [join]
      split <;> simp only [shape,fixed]
    choose a e x y z using each
    obtain ⟨m,k,l⟩ := assemble (univ : Finset V).sort a c (by simp) x y
    refine ⟨_,shape_branches _ a _ e,m,k.trans ?_,fun w r => ?_⟩
    · simpa using (Nat.cast_le (α := ℚ)).mpr budget
    obtain ⟨v,p⟩ := cover w r
    exact l v (by simp) _ (z v w p)
end ReachabilityPreservers.MDGC
