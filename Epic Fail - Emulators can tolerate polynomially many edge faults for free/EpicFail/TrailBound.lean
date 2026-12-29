import EpicFail.Exchange

noncomputable section
namespace EpicFail.Odd
variable {V : Type*} {H : Edges V} {B : Blocks V} {x y u v : V}
  {l t : List V} {e : Sym2 V} {i j k m n : ℕ}

theorem finish_append (u : V) (l t : List V) :
    (l ++ t).getLastD u = t.getLastD (l.getLastD u) := by
  induction l generalizing u with
  | nil => simp
  | cons a l ih => simp only [List.cons_append,List.getLastD_cons,ih]

theorem edges_append (u : V) (l t : List V) :
    edges u (l ++ t) = edges u l ++ edges (l.getLastD u) t := by
  induction l generalizing u with
  | nil => simp [edges]
  | cons a l ih => simp only [List.cons_append,List.getLastD_cons,edges,ih]

theorem split_at (he : e ∈ edges u l) :
    ∃ a b z, l = a ++ z::b ∧ s(a.getLastD u,z) = e := by
  induction l generalizing u with
  | nil => simp [edges] at he
  | cons v l ih =>
    rw [edges,List.mem_cons] at he
    rcases he with rfl|he
    · exact ⟨[],l,v,rfl,rfl⟩
    obtain ⟨a,b,z,rfl,eq⟩ := ih he
    exact ⟨v::a,b,z,rfl,by rw [List.getLastD_cons]; exact eq⟩

/-- Simple paths qualify. This version also permits repeated vertices, as
long as the walk has no repeated edge and each edge has at most one outgoing block. -/
structure Short (H : Edges V) (B : Blocks V) (u v : V) (n : ℕ) (l : List V) : Prop where
  len : l.length = n
  finish : l.getLastD u = v
  trail : (edges u l).Nodup
  inside : ∀ a ∈ edges u l, a ∈ H
  unique : ∀ a ∈ edges u l, ∀ b ∈ edges u l, ∀ c ∈ edges u l,
    (a,b) ∈ B → (a,c) ∈ B → b = c

theorem Short.sub (p : Short H B u v n l) (len : t.length = j) (fin : t.getLastD x = y)
    (nd : (edges x t).Nodup) (sub : edges x t ⊆ edges u l) :
    Short H B x y j t :=
  ⟨len,fin,nd,fun a ha => p.inside a (sub ha),fun a ha b hb c hc =>
    p.unique a (sub ha) b (sub hb) c (sub hc)⟩

theorem Short.split (p : Short H B u v n (l ++ y::t)) (eq : l.getLastD u = x) :
    Short H B u x l.length l ∧ Short H B y v t.length t := by
  have nd := p.trail
  have ff := p.finish
  rw [edges_append,edges,List.nodup_append,List.nodup_cons] at nd
  rw [finish_append,List.getLastD_cons] at ff
  exact ⟨p.sub rfl eq nd.1 (by rw [edges_append]; exact List.subset_append_left _ _),
    p.sub rfl ff nd.2.1.2 (by rw [edges_append,edges]; simp)⟩

variable [DecidableEq V] {r : Sym2 V → ℕ}

theorem cover_edges (simple : ∀ x, s(x,x) ∉ H) (hi : Set.InjOn r (H : Set _))
    (hd : Double H r k B) (sparse : ∀ a ∈ H, (partners B a).card ≤ m)
    (u v : V) (len : 2*n ≤ k+1) (pos : 0 < n) :
    ∃ S : Edges V, S.card ≤ m+1 ∧ ∀ l, Short H B u v n l → ∃ e ∈ S, e ∈ edges u l := by
  classical
  let A := H.filter fun a => ∃ l, Short H B u v n l ∧ a ∈ edges u l
  have act : ∀ l, Short H B u v n l → ∀ a ∈ edges u l, a ∈ A :=
    fun l p a ha => Finset.mem_filter.mpr ⟨p.inside a ha,l,p,ha⟩
  by_cases hn : A.Nonempty
  · obtain ⟨e,he,hmax⟩ := Finset.exists_max_image A r hn
    obtain ⟨hE,l,p,hl⟩ := Finset.mem_filter.mp he
    refine ⟨insert e (partners B e),(Finset.card_insert_le _ _).trans
      (Nat.succ_le_succ (sparse e hE)),?_⟩
    intro t q
    have incl : ∀ a ∈ edges u l ++ edges u t, a ∈ A := fun a ha =>
      (List.mem_append.mp ha).elim (act l p a) (act t q a)
    obtain ⟨a,ha,hb⟩ := exchange simple hi hd p.trail hl (p.finish.trans q.finish.symm)
      (fun a ha => (Finset.mem_filter.mp (incl a ha)).1)
      (fun a ha => hmax a (incl a ha)) (.inr ⟨by rw [p.len,q.len]; omega,p.unique e hl⟩)
    refine ⟨a,Finset.mem_insert.mpr ?_,ha⟩
    exact hb.imp_right fun h => Finset.mem_union_left _ (Three.mem_row.mpr h)
  · refine ⟨∅,by simp,?_⟩
    intro l p
    have ne : 0 < (edges u l).length := by rw [edges_length,p.len]; exact pos
    exact (hn ⟨_,act l p _ (List.getElem_mem ne)⟩).elim

/-- Lemma 6.2 with all length and orientation factors explicit. -/
theorem short_count (simple : ∀ x, s(x,x) ∉ H) (hi : Set.InjOn r (H : Set _))
    (hd : Double H r k B) (sparse : ∀ a ∈ H, (partners B a).card ≤ m)
    (u v : V) (len : 2*n ≤ k+1) :
    ∃ S : Finset (List V), S.card ≤ ((m+1)*((k+1)*2))^(n-1) ∧
      ∀ l, Short H B u v n l → l ∈ S := by
  let M := (m+1)*((k+1)*2)
  have hp : 0 < M := by unfold M; positivity
  induction n using Nat.strong_induction_on generalizing u v with
  | h n ih =>
    by_cases zero : n = 0
    · subst n
      refine ⟨{[]},by simp,fun l p => ?_⟩
      simp [List.eq_nil_of_length_eq_zero p.len]
    by_cases one : n = 1
    · subst n
      refine ⟨{[v]},by simp,fun l p => ?_⟩
      obtain ⟨a,ha⟩ := List.length_eq_one_iff.mp p.len
      have h := p.finish
      simp [ha] at h
      simp [ha,h]
    obtain ⟨S,hs,cover⟩ := cover_edges simple hi hd sparse u v len (by omega : 0 < n)
    have at_pos : ∀ (i : ℕ) (x y : V), ∃ T : Finset (List V), T.card ≤ M^(n-2) ∧
        ∀ a b, a.length = i → a.getLastD u = x → Short H B u v n (a ++ y::b) →
          a ++ y::b ∈ T := by
      intro i x y
      by_cases lt : i < n
      · obtain ⟨P,p1,p2⟩ := ih i lt u x (by omega)
        obtain ⟨Q,q1,q2⟩ := ih (n-i-1) (by omega) y v (by omega)
        refine ⟨(P ×ˢ Q).image (fun z => z.1 ++ y::z.2),?_,?_⟩
        · refine Finset.card_image_le.trans ?_
          rw [Finset.card_product]
          refine (Nat.mul_le_mul p1 q1).trans ?_
          rw [← pow_add]
          exact Nat.pow_le_pow_right hp (by omega)
        · intro a b ha hx p
          obtain ⟨pa,pb⟩ := p.split hx
          have total := p.len
          rw [List.length_append,List.length_cons] at total
          rw [ha] at pa
          rw [show b.length = n-i-1 by omega] at pb
          exact Finset.mem_image.mpr ⟨(a,b),Finset.mem_product.mpr ⟨p2 a pa,q2 b pb⟩,rfl⟩
      · refine ⟨∅,by simp,?_⟩
        intro a b ha hx p
        have := p.len
        rw [List.length_append,List.length_cons] at this
        omega
    choose T cap mem using at_pos
    let U := fun (e : Sym2 V) i =>
      T i (Three.ends e).1 (Three.ends e).2 ∪ T i (Three.ends e).2 (Three.ends e).1
    let R := fun e => (Finset.range n).biUnion (U e)
    have rc : ∀ e, (R e).card ≤ (k+1)*(2*M^(n-2)) := by
      intro e
      refine (Finset.card_biUnion_le_card_mul _ _ _ ?_).trans
        (Nat.mul_le_mul_right _ (by rw [Finset.card_range]; omega))
      intro i _
      unfold U
      rw [two_mul]
      exact (Finset.card_union_le _ _).trans (Nat.add_le_add (cap _ _ _) (cap _ _ _))
    refine ⟨S.biUnion R,?_,?_⟩
    · refine (Finset.card_biUnion_le_card_mul _ _ _ (fun e _ => rc e)).trans
        ((Nat.mul_le_mul_right _ hs).trans ?_)
      change _ ≤ M^(n-1)
      rw [show n-1 = n-2+1 by omega,pow_succ]
      unfold M
      exact le_of_eq (by ring)
    intro l p
    obtain ⟨e,he,hl⟩ := cover l p
    obtain ⟨a,b,z,rfl,eq⟩ := split_at hl
    refine Finset.mem_biUnion.mpr ⟨e,he,Finset.mem_biUnion.mpr ⟨a.length,
      Finset.mem_range.mpr ?_,Finset.mem_union.mpr ?_⟩⟩
    · have := p.len
      rw [List.length_append,List.length_cons] at this
      omega
    · rcases Sym2.eq_iff.mp (eq.trans (Three.spec e).symm) with ⟨hx,hz⟩|⟨hx,hz⟩
      · subst z; exact .inl (mem _ _ _ a b rfl hx p)
      · subst z; exact .inr (mem _ _ _ a b rfl hx p)

end EpicFail.Odd
