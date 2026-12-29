import Detour.Route
namespace VeryFaulty.Detour
open Source Node Finset
variable {d r : ℕ}

/-- Directed unit-weight exact single-pair preservation under at most
one failed input arc, including the empty failure set. -/
def Preserves {A : Type} [DecidableEq A] (G H : Edges A) (s t : A) :=
  H ⊆ G ∧ ∀ F : Edges A, F ⊆ G → F.card ≤ 1 →
    ∀ m, Path (InGraph (G \ F)) s t m →
      ∃ b ≤ m, Path (InGraph (H \ F)) s t b

def point (z : Job d r) (i : ℕ) (hi : i ≤ K r) : V d r :=
  ⟨grid (loc z i),gmem z i hi⟩

def critical (q : Job d r × Fin (K r)) :=
  (point q.1 q.2.val q.2.isLt.le,point q.1 (q.2.val+1) q.2.isLt)

theorem key_inj : Function.Injective (critical (d := d) (r := r)) := by
  intro x y h
  apply unique_step
  exact Prod.ext (Node.grid.inj (congrArg Subtype.val (Prod.mk.inj h).1))
    (Node.grid.inj (congrArg Subtype.val (Prod.mk.inj h).2))

theorem force {H : Edges (V d r)}
    (ok : Preserves (graph d r) H (src d r) (dst d r))
    (z : Job d r) (i : Fin (K r)) : critical (z,i) ∈ H := by
  obtain ⟨m,cap,q⟩ := ok.2 {failed z} (singleton_subset_iff.mpr (legal z)) (by simp) _
    (by rw [sdiff_singleton_eq_erase]; exact witness z)
  rw [sdiff_singleton_eq_erase] at q
  by_contra miss
  have down {x y : V d r} {a : ℕ} (p : Path (InGraph (H.erase (failed z))) x y a) :
      Path (Survive z i) x.val y.val a := by
    induction p with
    | nil => exact .nil _
    | step e _ ih =>
      obtain ⟨ne,he⟩ := mem_erase.mp e
      refine .step ⟨(graph_mem _ _).mp (ok.1 he),?_,?_⟩ ih
      · intro h
        exact ne (Prod.ext (Subtype.ext (Prod.mk.inj h).1) (Subtype.ext (Prod.mk.inj h).2))
      · intro h
        apply miss
        have eq := Prod.mk.inj h
        exact (show (_,_) = critical (z,i) from
          Prod.ext (Subtype.ext eq.1) (Subtype.ext eq.2)) ▸ he
  exact cap.not_gt (barrier z i (down q))

theorem lower {H : Edges (V d r)}
    (ok : Preserves (graph d r) H (src d r) (dst d r)) :
    d^4*r*r*K r ≤ H.card := by
  have cover : (univ : Finset (Job d r × Fin (K r))).image critical ⊆ H :=
    image_subset_iff.mpr fun q _ => force ok q.1 q.2
  have a := card_le_card cover
  rw [card_image_of_injective _ key_inj,card_univ] at a
  rw [Fintype.card_prod,show Fintype.card (Job d r) = d^4*r*r by
    unfold Job; rw [Fintype.card_prod,sizeG,Fintype.card_prod,Fintype.card_fin]; ring,
    Fintype.card_fin] at a
  exact a

theorem ground (d r : ℕ) : M d r + 1 ≤ Fintype.card (V d r) := by
  have sub : (range (M d r+1)).image base ⊆ nodes d r :=
    image_subset_iff.mpr fun _ h => bmem (Nat.le_of_lt_succ (mem_range.mp h))
  have a := card_le_card sub
  rw [card_image_of_injective _ (fun _ _ h => Node.base.inj h),card_range] at a
  simpa [V] using a

theorem loopless (x : V d r) : (x,x) ∉ graph d r := by
  rw [graph_mem]
  suffices ∀ a b : Node d r, Arc a b → a ≠ b from fun h => this _ _ h rfl
  intro a b e
  cases e <;> try simp; done
  intro h
  have := congrArg Prod.fst (Node.grid.inj h)
  simp only [go,one_mul] at this; omega

/-- An unbounded sequence of finite loopless directed graphs with unit arcs.
The edge count divided by vertex count is at least d/41. -/
theorem family (d : ℕ) (hd : 0 < d) :
    d^14+1 ≤ Fintype.card (V d (d^5)) ∧
    Fintype.card (V d (d^5)) ≤ 41*d^23 ∧
    src d (d^5) ≠ dst d (d^5) ∧
    ∀ H, Preserves (graph d (d^5)) H (src d (d^5)) (dst d (d^5)) → d^24 ≤ H.card := by
  have eq : M d (d^5) = d^14 := by unfold M K; ring
  refine ⟨by rw [← eq]; exact ground _ _,by simpa [V] using budget d hd,?_,?_⟩
  · intro h
    have zero : 0 = M d (d^5) := Node.base.inj (congrArg Subtype.val h)
    rw [eq] at zero
    exact (Nat.pow_pos hd (n := 14)).ne' zero.symm
  intro H ok
  exact (show d^24 = d^4*d^5*d^5*K (d^5) by unfold K; ring).trans_le (lower ok)

/-- Negation of the directed O(n) upper assertion, v1 L87–88.
The linear factor and the starting size are both arbitrary. -/
theorem at_scale (C N d : ℕ) (hc : 41*C < d) (hn : N ≤ d) :
    ∃ (A : Type) (_ : Fintype A) (_ : DecidableEq A) (G : Edges A) (s t : A),
      N ≤ Fintype.card A ∧ s ≠ t ∧ (∀ x, (x,x) ∉ G) ∧
      ∀ H, Preserves G H s t → C * Fintype.card A < H.card := by
  have hd : 0 < d := by omega
  obtain ⟨lo,hi,diff,lb⟩ := family d hd
  refine ⟨V d (d^5),inferInstance,inferInstance,graph d (d^5),src d (d^5),dst d (d^5),?_,diff,loopless,?_⟩
  · have : d ≤ d^14 := Nat.le_pow (by decide)
    exact (hn.trans this).trans ((Nat.le_succ _).trans lo)
  intro H ok
  calc
    _ ≤ C*(41*d^23) := Nat.mul_le_mul_left _ hi
    _ = 41*C*d^23 := by ring
    _ < d*d^23 := Nat.mul_lt_mul_of_pos_right hc (Nat.pow_pos hd)
    _ = d^24 := by ring
    _ ≤ _ := lb H ok

/-- Negation of the directed O(n) upper assertion, v1 L87–88.
The linear factor and the starting size are both arbitrary. -/
theorem no_linear (C N : ℕ) :
    ∃ (A : Type) (_ : Fintype A) (_ : DecidableEq A) (G : Edges A) (s t : A),
      N ≤ Fintype.card A ∧ s ≠ t ∧ (∀ x, (x,x) ∉ G) ∧
      ∀ H, Preserves G H s t → C * Fintype.card A < H.card := by
  exact at_scale C N (41*C+N+1) (by omega) (by omega)

end VeryFaulty.Detour
