import MLWAS.Select
namespace MLWAS
open Finset
noncomputable section
open scoped Classical
variable {V : Type} {G : Graph V} {H F K : Edges V} {x y z : V} {A : Family V}
  {C U S : Finset V} {d t : ℕ}


def Hubs (H : Edges V) (A : Family V) (R : Finset V) :=
  ∀ C ∈ A, ∃ a ∈ R, ∀ u ∈ C, s(a,u) ∈ H

variable [Fintype V]

theorem Phase.center (p : Phase G t U A H) (hc : C ∈ A) :
    ∃ a, ∀ u ∈ C, s(a,u) ∈ H := by
  induction p with
  | stop => simp at hc
  | @step U D A H a h _ _ ih =>
    rcases mem_insert.mp hc with rfl|m
    · exact ⟨a,fun _ hu => mem_union_left _
        (in_stars (mem_insert_self ..) hu (mem_filter.mp (h hu)).2)⟩
    obtain ⟨b,hb⟩ := ih m
    exact ⟨b,fun u hu => mem_union_right _ (hb u hu)⟩

theorem hubs (p : Phase G t U A H) {M : Family V} (sub : M ⊆ A) :
    ∃ R, R.card ≤ M.card ∧ Hubs H M R := by
  let f (C : {c // c ∈ M}) := (p.center (sub C.property)).choose
  refine ⟨M.attach.image f,card_image_le.trans (by simp),?_⟩
  intro C hc
  exact ⟨f ⟨C,hc⟩,mem_image.mpr ⟨⟨C,hc⟩,mem_attach ..,rfl⟩,
    (p.center (sub hc)).choose_spec⟩

omit [Fintype V] in
/-- The local substitution in Corollary 2. A middle segment is routed
    via two adjacent hubs. The four spoke traversals cost at most 4W. -/
theorem detour {R : Finset V} {a b : V} {B : ℕ} (h : H ⊆ K)
    (span : Spans G K B R) (ha : a ∈ R) (hb : b ∈ R)
    (ax : s(a,x) ∈ H) (by' : s(b,y) ∈ H) (w : Walk G G.E x y d) :
    ∃ k, Walk G K x y k ∧ k ≤ d+B+4*G.W := by
  have aa := Walk.edge (G := G) (h ax)
  have bb := Walk.edge (G := G) (h by')
  have r := ((aa.mono span.1).append w).append (bb.rev.mono span.1)
  obtain ⟨k,q,l⟩ := span.2 _ ha _ hb _ r
  exact ⟨_,(aa.rev.append q).append bb,by
    have := (G.bounds _ (span.1 (h ax))).2
    have := (G.bounds _ (span.1 (h by'))).2
    omega⟩

omit [Fintype V] in
theorem stitch {D : Trip G} {M N : Family V} {R : Finset V} (sub : H ⊆ G.E)
    (h : H ⊆ K) (hub : Hubs H (M ∪ N) R) (span : Spans G K (2*G.W) R)
    (r : Walk G K D.x (getCut H M D).z (getCut H M D).left)
    (s : Walk G K D.y (getCut H N (back H M sub D)).z (getCut H N (back H M sub D)).left) :
    ∃ k, Walk G K D.x D.y k ∧ k ≤ D.len+6*G.W := by
  let l := getCut H M D
  let u := getCut H N (back H M sub D)
  have lt : l.left+l.right = D.len := l.total
  have ut : u.left+u.right = l.right := u.total
  change Walk G K D.x l.z l.left at r
  change Walk G K D.y u.z u.left at s
  rcases l.stop with h₁|⟨C,hc,hz⟩
  · rw [h₁.1] at r
    exact ⟨_,r,by omega⟩
  rcases u.stop with h₂|⟨B,hb,hu⟩
  · have e : u.z = l.z := h₂.1
    rw [e] at s
    exact ⟨_,r.append s.rev,by omega⟩
  obtain ⟨a,ha,ax⟩ := hub _ (mem_union_left _ hc)
  obtain ⟨b,hb',by'⟩ := hub _ (mem_union_right _ hb)
  have w : Walk G G.E l.z u.z u.right := u.rem.rev
  obtain ⟨k,q,c⟩ := detour h span ha hb' (ax _ hz) (by' _ hu) w
  exact ⟨_,(r.append q).append s.rev,by omega⟩

variable {ι : Type} (I : Finset ι) (D : ι → Trip G)

theorem two_sided (p : Phase G t univ A H) (k : ℕ) :
    ∃ K ⊆ G.E, (∀ i ∈ I, ∃ j, Walk G K (D i).x (D i).y j ∧ j ≤ (D i).len+6*G.W) ∧
      ∃ a b : ℕ, k*a ≤ cap G A I.card ∧ k*b ≤ cap G A I.card ∧
        (K.card:ℝ) ≤ H.card + (a:ℝ) + b +
          24 * Fintype.card V * G.W * Real.sqrt (2*k) := by
  obtain ⟨sub,diam,miss⟩ := p.valid
  have ready : Ready G A H := ⟨sub,diam,fun a => miss a (mem_univ _)⟩
  obtain ⟨M,hm,cm,bm⟩ := select I D ready k
  let D' := back H M sub ∘ D
  obtain ⟨N,hn,cn,bn⟩ := select I D' ready k
  obtain ⟨R,cr,hub⟩ := hubs p (union_subset hm hn)
  let X := additions I D H M
  let Y := additions I D' H N
  let Z := solve G R
  let K := H ∪ X ∪ Y ∪ Z
  obtain ⟨sx,cx⟩ := additions_spec I D H M
  obtain ⟨sy,cy⟩ := additions_spec I D' H N
  obtain ⟨sz,cz⟩ := subsetwise G R
  have sk : K ⊆ G.E := union_subset (union_subset (union_subset sub sx) sy) sz.1
  have hk : H ⊆ K := subset_union_left.trans (subset_union_left.trans subset_union_left)
  have xk : X ⊆ K := subset_union_right.trans (subset_union_left.trans subset_union_left)
  have yk : Y ⊆ K := subset_union_right.trans subset_union_left
  have span : Spans G K (2*G.W) R :=
    ⟨sk,fun x hx y hy => (sz.2 _ hx _ hy).mono subset_union_right⟩
  refine ⟨K,sk,?_,_,_,bm,bn,?_⟩
  · intro i hi
    exact stitch sub hk hub span (cut_pre I D hi hk xk) (cut_pre I D' hi hk yk)
  · have c : K.card ≤ H.card + bill I D H M + bill I D' H N + Z.card := by
      exact (card_union_le ..).trans (Nat.add_le_add_right
        ((card_union_le ..).trans (Nat.add_le_add
          ((card_union_le ..).trans (Nat.add_le_add le_rfl cx)) cy)) _)
    have r : R.card ≤ 2*k := by
      have := cr.trans (card_union_le M N)
      omega
    apply (Nat.cast_le.mpr c).trans
    rw [Nat.cast_add,Nat.cast_add,Nat.cast_add]
    apply add_le_add le_rfl
    exact cz.trans (mul_le_mul_of_nonneg_left
      (Real.sqrt_le_sqrt (by exact_mod_cast r)) (by positivity))

end
end MLWAS
