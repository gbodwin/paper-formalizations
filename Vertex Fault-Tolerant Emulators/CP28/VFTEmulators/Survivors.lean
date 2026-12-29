import VFTEmulators.Forest

namespace VFTEmulators
open Finset
open scoped ENNReal
noncomputable section
variable {B V : Type*} [DecidableEq V] [DecidableEq B]
  {k d f : ℕ} {G : Graph B} {π : B → V} {F : Sym2 B → Finset V}
  {P : Sym2 B → Fin k → Finset (Finset V)} {rank : Sym2 B → ℕ}
  {e : Sym2 B} {p : List (Sym2 B)} {x : B}

def leftEnd (π : B → V) (e : Sym2 B) := π (orientation e).1
def rightEnd (π : B → V) (e : Sym2 B) := π (orientation e).2

def support (π : B → V) (p : List (Sym2 B)) := p.toFinset.biUnion (parents π)

theorem in_support (π : B → V) (he : e ∈ p) :
    leftEnd π e ∈ support π p ∧ rightEnd π e ∈ support π p :=
  ⟨mem_biUnion.mpr ⟨e,List.mem_toFinset.mpr he,by simp [parents,leftEnd]⟩,
   mem_biUnion.mpr ⟨e,List.mem_toFinset.mpr he,by simp [parents,rightEnd]⟩⟩

omit [DecidableEq B] in
theorem parents_pair (π : B → V) (x y : B) :
    parents π s(x,y) = {π x,π y} := by
  rcases Sym2.eq_iff.mp (orient_eq s(x,y)) with h|h <;>
    simp only [parents,h.1,h.2]
  exact pair_comm ..

theorem support_bound (π : B → V) (h : Alternates G rank k e x p) :
    (support π p).card ≤ k+1 ∧ π x ∈ support π p := by
  induction h with
  | @one x y a =>
    simp only [support,List.toFinset_cons,List.toFinset_nil,insert_empty_eq,
      singleton_biUnion,parents_pair]
    exact ⟨(card_insert_le ..).trans (by simp),by simp⟩
  | @more j a last x y q _ _ _ _ ih =>
    have eq : support π (s(x,y) :: last :: q) = insert (π y) (support π (last :: q)) := by
      ext v
      constructor
      · intro h
        obtain ⟨a,ha,hv⟩ := mem_biUnion.mp h
        rcases List.mem_cons.mp (List.mem_toFinset.mp ha) with rfl|mem
        · rw [parents_pair] at hv
          rcases mem_insert.mp hv with rfl|b
          · exact mem_insert_of_mem ih.2
          exact mem_insert.mpr (.inl (mem_singleton.mp b))
        exact mem_insert_of_mem (mem_biUnion.mpr ⟨_,List.mem_toFinset.mpr mem,hv⟩)
      intro h
      rcases mem_insert.mp h with rfl|b
      · exact mem_biUnion.mpr ⟨s(x,y),by simp,by simp [parents_pair]⟩
      obtain ⟨a,ha,hv⟩ := mem_biUnion.mp b
      exact mem_biUnion.mpr ⟨a,List.mem_toFinset.mpr
        (List.mem_cons_of_mem _ (List.mem_toFinset.mp ha)),hv⟩
    rw [eq]
    exact ⟨(card_insert_le ..).trans (Nat.succ_le_succ ih.1),mem_insert_self ..⟩

structure GreedyRecord (G : Graph B) (π : B → V) (rank : Sym2 B → ℕ)
    (F : Sym2 B → Finset V) (f k : ℕ) (input : Graph V) (W : Sym2 V → ℝ≥0∞)
    (prefixH : Sym2 B → Graph V) : Prop where
  witness : ∀ e ∈ G, forces input (prefixH e) (undirected W) f (2*k-1)
    (leftEnd π e) (rightEnd π e) (F e)
  input_edge : ∀ a ∈ G, Adj input (leftEnd π a) (rightEnd π a)
  earlier : ∀ e ∈ G, ∀ a ∈ G, rank a < rank e →
    Adj (prefixH e) (leftEnd π a) (rightEnd π a) ∧
      W s(leftEnd π a,rightEnd π a) ≤ W s(leftEnd π e,rightEnd π e)

variable {input : Graph V} {W : Sym2 V → ℝ≥0∞} {prefixH : Sym2 B → Graph V}

omit [DecidableEq B] [DecidableEq V] in
theorem forcing_separates (record : GreedyRecord G π rank F f k input W prefixH)
    {D : Graph B} (sub : D ⊆ G)
    (avoid : ∀ e ∈ D, ∀ a ∈ D, leftEnd π a ∉ F e ∧ rightEnd π a ∉ F e) :
    Separated D (leftEnd π) (rightEnd π) rank k := by
  intro e he
  obtain ⟨_,hx,_,far⟩ := record.witness e (sub he)
  let c := W s(leftEnd π e,rightEnd π e)
  let H := prefixH e
  let w := undirected W
  let U := F e
  let x := leftEnd π e
  refine ⟨cost input H w U x,c,self H _ hx,
    lt_of_le_of_lt (mul_le_mul' (by exact_mod_cast (show k ≤ 2*k-1 by omega)) le_rfl) far,?_⟩
  intro a ha lt
  obtain ⟨m,n⟩ := avoid e he a ha
  obtain ⟨haH,le⟩ := record.earlier e (sub he) a (sub ha) lt
  have inp := record.input_edge a (sub ha)
  have lh : cost input H w U (leftEnd π a) (rightEnd π a) ≤ c :=
    (edge _ m n haH).trans ((edge _ m n inp).trans le)
  have rh : cost input H w U (rightEnd π a) (leftEnd π a) ≤ c :=
    (edge _ n m haH.rev).trans ((edge _ n m inp.rev).trans
      ((congrArg W Sym2.eq_swap).le.trans le))
  exact ⟨(tri H _ U x (rightEnd π a) _).trans (add_le_add le_rfl rh),
    (tri H _ U x (leftEnd π a) _).trans (add_le_add le_rfl lh)⟩

variable [Fintype V] {w : V → Fin d} {c : Fin d}

omit [DecidableEq B] in
theorem clean_avoids (he : e ∈ split G π c F P w) {v : V} (hv : w v = c) :
    v ∉ F e := by
  intro mem
  obtain ⟨live,ok⟩ := mem_sdiff.mp (mem_filter.mp he).2
  apply ok
  apply mem_union.mpr
  left
  refine mem_biUnion.mpr ⟨v,mem,mem_filter.mpr ⟨mem_univ _,?_⟩⟩
  intro y hy
  rcases mem_insert.mp hy with rfl|h
  · exact hv
  exact (mem_filter.mp live).2 y h

theorem surviving_support (h : ∀ e ∈ p, e ∈ split G π c F P w) :
    w ∈ survive c (support π p) := by
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  intro v hv
  obtain ⟨a,ha,mem⟩ := mem_biUnion.mp hv
  have live := (mem_sdiff.mp (mem_filter.mp (h a (List.mem_toFinset.mp ha))).2).1
  exact (mem_filter.mp live).2 _ mem

theorem surviving_simple (record : GreedyRecord G π rank F f k input W prefixH)
    (hw : Set.InjOn rank ↑G) (h : Alternates (split G π c F P w) rank k e x p) :
    (support π p).card = k+1 := by
  obtain ⟨len,nd,_,inside,_⟩ := alternating_info h
  have sub : p.toFinset ⊆ split G π c F P w :=
    fun a ha => inside a (List.mem_toFinset.mp ha)
  have live := (mem_filter.mp (surviving_support inside)).2
  have inc := fun a (ha : a ∈ p.toFinset) => in_support π (List.mem_toFinset.mp ha)
  have proj : p.toFinset ⊆ G := sub.trans (filter_subset ..)
  have sep := forcing_separates record proj (fun a ha b hb =>
    ⟨clean_avoids (sub ha) (live _ (inc b hb).1),clean_avoids (sub ha) (live _ (inc b hb).2)⟩)
  have cnt := (List.toFinset_card_of_nodup nd).trans len
  obtain ⟨bound,m⟩ := support_bound π h
  have strict := separated_forest (support π p) ⟨_,m⟩ inc sep
    (fun _ a _ b => hw (proj a) (proj b)) cnt.le
  omega

end
end VFTEmulators
