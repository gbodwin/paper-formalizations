import Spanning.GuardEdges

namespace Spanning.Lower.Guard
open Finset Exposure
variable {n b N p q k d a : ℕ}

noncomputable def excess (L : Fin b × Vertex n ≃ Vertex N) (x : Boards n b)
    (P : Scheme N p q) (k s : ℕ) :=
  (wins P (copies L x) k false).filter fun i => s < (quietEdges L x (P.program i)).card

/-- Product-law localization with an explicit budget. The input order
on each copy can be arbitrary. At every occurrence of the same seed
the local decisions are exactly the same. The density test uses shared
uniform incidence-slot samples. -/
theorem localized {s : ℕ} (L : Fin b × Vertex n ≃ Vertex N)
    {J : Type} (U : Finset J) (showI : J → Input n) (live : U.Nonempty)
    (regular : ∀ I ∈ U, ∀ v, (showI I).degree v = d)
    (bp : 0 < b) (np : 0 < n) (dp : 0 < d) (ap : 0 < a)
    (P : Scheme N p q)
    (ok : ∀ x ∈ boards U b, 2*P.coins.card ≤ 3*(wins P (copies L (showI ∘ x)) k false).card)
    (rare : 96*(∑ x ∈ boards U b, (excess L (showI ∘ x) P k s).card) ≤ (boards U b).card*P.coins.card)
    (budget : 32*(p*(n*d)+a*5*(2*s+p*(n*d))) ≤ b*(n*d)) :
    ∃ Q : ReaderTree n (probes q a),
    4*(∑ I ∈ U, errorBit
      (Spans (showI I).graph (projected (port n d) (showI I) (answers (port n d) (showI I) Q)) ∧
        a*(projected (port n d) (showI I) (answers (port n d) (showI I) Q)).card ≤ 2*(n*d))) ≤ U.card := by
  classical
  obtain ⟨dummy,hm⟩ := live
  let S := fun (I : Input n) t => Spans I.graph (projected (port n d) I t)
  let C := P.coins
  let W := fun (x : Fin b → J) => wins P (copies L (showI ∘ x)) k false
  let G := fun (x : Fin b → J) =>
    (W x).filter fun i => (quietEdges L (showI ∘ x) (P.program i)).card ≤ s
  let D := fun (x : Fin b → J) => (excess L (showI ∘ x) P k s).card
  have bound (x : Fin b → J) (hx : x ∈ boards U b) : 2*C.card ≤ 3*((G x).card + D x) := by
    have h := card_filter_add_card_filter_not (s := W x)
      (fun i => (quietEdges L (showI ∘ x) (P.program i)).card ≤ s)
    simp only [not_le] at h
    exact (ok x hx).trans_eq (congrArg (3*·) h.symm)
  let F := fun (x : Fin b → J) (i : P.Seed) j => specialize L (showI ∘ x) (showI dummy) (P.program i) j
  let X := fun (x : Fin b → J) (i : P.Seed) => touched L (showI ∘ x) (P.program i)
  have reg : ∀ x ∈ boards U b, ∀ j v, (showI (x j)).degree v = d :=
    fun _ hx j => regular _ (Fintype.mem_piFinset.mp hx j)
  have fixed : ∀ x j I i, F (Function.update x j I) i j = F x i j := by
    intro x j I i
    have e : Function.update (showI ∘ Function.update x j I) j (showI dummy) =
        Function.update (showI ∘ x) j (showI dummy) := by
      funext v
      by_cases h : v = j <;> simp [h]
    simp only [F,specialize,e]
  have m : Fintype.card (Ticket n d) = n*d := by
    rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin]
  have h := transfer (b := b) (p := p) (K := 2*s+p*Fintype.card (Ticket n d)) (d := a)
    U showI ⟨dummy,hm⟩ bp (port n d) S (fun I hI => projected_mono (showI I) (regular I hI))
    C P.live G F fixed X (fun _ _ => (filter_subset _ _).trans (filter_subset _ _)) D bound rare
    (fun x hx i hi j hj => local_spans L (showI ∘ x) (showI dummy) _ j (reg x hx j) (mem_filter.mp (mem_filter.mp hi).1).2 hj)
    (fun x hx i hi => accepted_size L (showI ∘ x) (showI dummy) _ (reg x hx) (mem_filter.mp (mem_filter.mp hi).1).2 (mem_filter.mp hi).2)
    (fun _ _ _ _ => touched_size ..)
    (show 0 < Fintype.card (Ticket n d) by rw [m]; exact Nat.mul_pos np dp) ap
    (by rw [m];exact budget)
  obtain ⟨Q,w⟩ := h
  refine ⟨Q,le_trans (Nat.mul_le_mul_left _ (sum_le_sum ?_)) w⟩
  intro I _
  unfold errorBit
  split
  · exact Nat.zero_le _
  rename_i fail
  split
  · rename_i e
    exfalso
    apply fail
    refine ⟨e.1,?_⟩
    rw [← m]
    exact (Nat.mul_le_mul_left _ card_image_le).trans e.2
  exact le_rfl

theorem product_reader (L : Fin b × Vertex n ≃ Vertex N)
    {J : Type} (U : Finset J) (showI : J → Input n) (live : U.Nonempty)
    (regular : ∀ I ∈ U, ∀ v, (showI I).degree v = d)
    (bp : 0 < b) (np : 0 < n) (dp : 0 < d) (ap : 0 < a)
    (P : Scheme N p q)
    (ok : ∀ x ∈ boards U b, 2*P.coins.card ≤ 3*(wins P (copies L (showI ∘ x)) k false).card)
    (budget : 32*(p*(n*d)+a*5*(2*k+p*(n*d))) ≤ b*(n*d)) :
    ∃ Q : ReaderTree n (probes q a),
    4*(∑ I ∈ U, errorBit
      (Spans (showI I).graph (projected (port n d) (showI I) (answers (port n d) (showI I) Q)) ∧
        a*(projected (port n d) (showI I) (answers (port n d) (showI I) Q)).card ≤ 2*(n*d))) ≤ U.card := by
  classical
  apply localized L U showI live regular bp np dp ap P ok _ budget
  have z (x : Fin b → J) : excess L (showI ∘ x) P k k = ∅ := by
    apply eq_empty_of_forall_notMem
    intro i hi
    obtain ⟨w,t⟩ := mem_filter.mp hi
    exact (quiet_size L _ _ (mem_filter.mp w).2).not_gt t
  simp [z]

/-- A 2/3 distributional obstruction suffices. The hypothesis is not
the worst-case theorem of [23]. It is isolated so its use is explicit. -/
theorem product_lower (L : Fin b × Vertex n ≃ Vertex N)
    (U : Finset (Input n)) (live : U.Nonempty)
    (regular : ∀ I ∈ U, ∀ v, I.degree v = d)
    (bp : 0 < b) (np : 0 < n) (dp : 0 < d) (ap : 0 < a)
    (P : Scheme N p q)
    (ok : ∀ x ∈ boards U b, 2*P.coins.card ≤ 3*(wins P (copies L x) k false).card)
    (hard : ∀ Q : ReaderTree n (probes q a),
      U.card ≤ 3*(∑ I ∈ U, errorBit
        (Spans I.graph (projected (port n d) I (answers (port n d) I Q)) ∧
          a*(projected (port n d) I (answers (port n d) I Q)).card ≤ 2*(n*d)))) :
    b*(n*d) < 32*(p*(n*d)+a*5*(2*k+p*(n*d))) := by
  by_contra! e
  obtain ⟨Q,w⟩ := product_reader L U id live regular bp np dp ap P ok e
  simp only [id_eq] at w
  have z := hard Q
  have h := card_pos.mpr live
  omega

end Spanning.Lower.Guard
