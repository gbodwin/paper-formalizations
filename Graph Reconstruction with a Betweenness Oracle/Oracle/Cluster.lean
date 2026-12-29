import Oracle.Split

namespace Oracle
open SimpleGraph Finset Classical
noncomputable section
variable {V : Type} {G : SimpleGraph V} {A : Finset V} {a u v : V} {D M : ℕ}

/-- Definitions 22 and 24. Including a itself in the second comparison is redundant. -/
def Closer (G : SimpleGraph V) (A : Finset V) (w v : V) :=
  ∀ b ∈ A, G.dist w v < G.dist b v
def Near (G : SimpleGraph V) (A : Finset V) (a v : V) :=
  ∀ b ∈ A, G.dist a v < G.dist b v + 2

theorem claim25 (h : A.Nonempty) (e : G.Adj u v) :
    ∃ a ∈ A, Near G A a u ∧ Near G A a v := by
  obtain ⟨a,ha,best⟩ := exists_min_image A (fun x => min (G.dist x u) (G.dist x v)) h
  refine ⟨a,ha,?_⟩
  have := dist_eq_one_iff_adj.mpr e
  have := dist_eq_one_iff_adj.mpr e.symm
  have := e.reachable.dist_triangle_right a
  have := e.symm.reachable.dist_triangle_right a
  constructor <;> intro b hb <;> have := best b hb <;> omega

variable [Fintype V]
def cell (G : SimpleGraph V) (A : Finset V) (a : V) := univ.filter (Near G A a)
def cluster (G : SimpleGraph V) (A : Finset V) (w : V) := univ.filter (Closer G A w)
def nbr (G : SimpleGraph V) (a : V) := univ.filter (G.Adj a)

theorem claim26 (c : G.Connected) (bd : Bound G D)
    (small : ∀ w, (cluster G A w).card ≤ M) (a : V) :
    (cell G A a).card ≤ 1 + D + D * (D * M) := by
  have deg (v) : (nbr G v).card ≤ D := bd v _ (fun _ h => (mem_filter.mp h).2)
  let F := fun u => (nbr G u).biUnion (cluster G A)
  have sub : cell G A a ⊆ insert a (nbr G a ∪ (nbr G a).biUnion F) := by
    intro v hv
    have h := (mem_filter.mp hv).2
    by_cases av : v = a
    · exact mem_insert.mpr (.inl av)
    apply mem_insert_of_mem
    obtain ⟨u,e,b⟩ := first (c a v) (Ne.symm av)
    by_cases uv : u = v
    · subst u
      exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,e⟩)
    obtain ⟨w,f,d⟩ := first (c u v) uv
    refine mem_union_right _ (mem_biUnion.mpr ⟨u,mem_filter.mpr ⟨mem_univ _,e⟩,
      mem_biUnion.mpr ⟨w,mem_filter.mpr ⟨mem_univ _,f⟩,mem_filter.mpr ⟨mem_univ _,?_⟩⟩⟩)
    intro z hz
    have := h z hz
    have := b.2.2
    have := d.2.2
    have := dist_eq_one_iff_adj.mpr e
    have := dist_eq_one_iff_adj.mpr f
    omega
  have m (u) : (F u).card ≤ D*M :=
    (unionBound _ _ (fun w _ => small w)).trans (Nat.mul_le_mul_right M (deg u))
  have l := (unionBound (nbr G a) F (fun u _ => m u)).trans (Nat.mul_le_mul_right _ (deg a))
  apply (card_le_card sub).trans
  apply (card_insert_le _ _).trans
  have := card_union_le (nbr G a) ((nbr G a).biUnion F)
  have := deg a
  omega

theorem claim27 (c : G.Connected) (A : Finset V) (a : V) : Star G a (cell G A a) where
  root := mem_filter.mpr ⟨mem_univ _,fun b _ => by simp⟩
  reach := fun _ => c _ _
  closed := by
    intro w v hv h
    refine mem_filter.mpr ⟨mem_univ _,fun b hb => ?_⟩
    have := (mem_filter.mp hv).2 b hb
    have := h.2.2
    have := h.2.1.dist_triangle_right b
    omega

theorem local_reconstruction (G : SimpleGraph V) (A : Finset V) (h : A.Nonempty)
    (cap : ∀ a ∈ A, (cell G A a).card ≤ M) :
    Learns (fun H => H.Connected ∧ ∀ a ∈ A, H.dist a = G.dist a)
      (fun H => H) (A.card * (3*M^2)) := by
  let F (H : SimpleGraph V) (a : V) (u v : V) :=
    u ∈ cell G A a ∧ v ∈ cell G A a ∧ H.Adj u v
  apply Learns.post (f := fun H (a : ↥A) => F H a)
  · apply batch A F
    intro a ha
    have q := (claim12 (cell G A a) a).weaken (Nat.mul_le_mul_left 3 (Nat.pow_le_pow_left (cap a ha) 2))
    have st (H : SimpleGraph V) (p : H.Connected ∧ ∀ a ∈ A, H.dist a = G.dist a) :
        Star H a (cell G A a) := by
      have eq : cell H A a = cell G A a := by
        ext v
        simp only [cell,mem_filter,mem_univ,true_and,Near,p.2 _ ha]
        exact forall_congr' fun b => forall_congr' fun hb => by rw [p.2 b hb]
      rw [← eq]
      exact claim27 p.1 A a
    apply (q.restrict st).post
    intro H _ K _ e
    funext u v
    by_cases hu : u ∈ cell G A a
    · by_cases hv : v ∈ cell G A a
      · exact propext (by simpa [F,hu,hv] using iff_of_eq (congrFun (congrFun e ⟨u,hu⟩) ⟨v,hv⟩).symm)
      · simp [F,hv]
    · simp [F,hu]
  · intro H p K q e
    apply SimpleGraph.ext
    funext u v
    have imp (L N : SimpleGraph V) (l : ∀ a ∈ A, L.dist a = G.dist a)
        (eq : (fun a : ↥A => F L a) = fun a : ↥A => F N a) (ed : L.Adj u v) : N.Adj u v := by
      obtain ⟨a,ha,hu,hv⟩ := claim25 h ed
      have near (z) (hz : Near L A a z) : z ∈ cell G A a :=
        mem_filter.mpr ⟨mem_univ _,fun b hb => by rw [← l a ha,← l b hb]; exact hz b hb⟩
      have pair : F L a u v := ⟨near u hu,near v hv,ed⟩
      have ee : F L a u v = F N a u v := congrFun (congrFun (congrFun eq ⟨a,ha⟩) u) v
      exact (Eq.mp ee pair).2.2
    exact propext ⟨imp H K p.2 e.symm,imp K H q.2 e⟩

end
end Oracle
