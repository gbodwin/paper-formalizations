import PartialEFT.Dispersion

namespace PartialEFT.Graph
open Finset
variable {V E : Type} [LinearOrder E] {G : Graph V E} {H : Finset E}
  {p : List E} {e d : E} {k : ℕ}

theorem Alt.snoc (h : Alt (p ++ [e])) (up : p.length % 2 = 0 → e < d)
    (down : p.length % 2 = 1 → d < e) : Alt ((p ++ [e]) ++ [d]) := by
  intro a x y b eq
  cases b using List.reverseRecOn with
  | nil =>
    rw [show a ++ [x,y] = (a ++ [x]) ++ [y] by simp] at eq
    obtain ⟨i,rfl⟩ := List.append_singleton_inj.mp eq
    obtain ⟨rfl,rfl⟩ := List.append_singleton_inj.mp i
    exact ⟨up,down⟩
  | append_singleton b z =>
    rw [show a ++ x :: y :: (b ++ [z]) = (a ++ x :: y :: b) ++ [z] by simp] at eq
    exact h a x y b (List.append_singleton_inj.mp eq).1

def Trail (G : Graph V E) (H : Finset E) (k : ℕ) (p : List E) : Prop :=
  (∃ s t, G.Walk s t p) ∧ (∀ d ∈ p, d ∈ H) ∧ p.Nodup ∧ Alt p ∧ p.length = k

variable [Fintype V]

theorem trim (G : Graph V E) (H : Finset E) (k : ℕ) :
    ∃ R : Finset E, R.card ≤ Fintype.card V ∧
      ∀ v u e, G.Link e v u → e ∈ H \ R →
      ∃ d ∈ R, d ∈ H ∧ (∃ w, G.Link d v w) ∧
        (k % 2 = 0 → e < d) ∧ (k % 2 = 1 → d < e) := by
  classical
  let I (v : V) := H.filter (fun d => ∃ w, G.Link d v w)
  let S (v : V) := if h : (I v).Nonempty then
      {if k % 2 = 0 then (I v).max' h else (I v).min' h} else (∅ : Finset E)
  refine ⟨univ.biUnion S,?_,?_⟩
  · simpa using union_bound univ S 1 (by intro v _; unfold S; split <;> simp)
  intro v u e l he
  have mem : e ∈ I v := mem_filter.mpr ⟨(mem_sdiff.mp he).1,_,l⟩
  have z : (I v).Nonempty := ⟨_,mem⟩
  let d := if k % 2 = 0 then (I v).max' z else (I v).min' z
  have m : d ∈ I v := by unfold d; split; exact max'_mem _ _; exact min'_mem _ _
  have i : d ∈ univ.biUnion S := mem_biUnion.mpr ⟨v,mem_univ _,by simp [S,z,d]⟩
  have ne : e ≠ d := fun eq => (mem_sdiff.mp he).2 (eq.symm ▸ i)
  refine ⟨d,i,(mem_filter.mp m).1,(mem_filter.mp m).2,?_,?_⟩
  · intro a
    exact lt_of_le_of_ne (by simpa [d,a] using le_max' _ _ mem) ne
  · intro a
    exact lt_of_le_of_ne (by simpa [d,a] using min'_le _ _ mem) ne.symm

theorem lemma42 (G : Graph V E) (hn : 0 < Fintype.card V) (hk : 0 < k)
    (large : k * Fintype.card V ≤ H.card) : ∃ p, G.Trail H k p := by
  induction k generalizing H with
  | zero => omega
  | succ k ih =>
    rw [Nat.succ_mul] at large
    by_cases z : k = 0
    · subst k
      obtain ⟨e,he⟩ := card_pos.mp (by omega : 0 < H.card)
      refine ⟨[e],⟨_,_,Link.one (G := G) (Or.inl ⟨rfl,rfl⟩)⟩,by simpa using he,
        by simp,?_,rfl⟩
      intro a x y b eq
      have := congrArg List.length eq
      simp at this
      omega
    obtain ⟨R,bound,step⟩ := G.trim H (k-1)
    have := card_le_card_sdiff_add_card (s := H) (t := R)
    obtain ⟨p,⟨s,t,w⟩,sub,nodup,alt,len⟩ := ih (H := H \ R) (by omega) (by omega)
    have hp : p ≠ [] := by rintro rfl; simp at len; omega
    obtain ⟨a,e,rfl⟩ : ∃ a e, p = a ++ [e] := ⟨_,_,(List.dropLast_append_getLast hp).symm⟩
    obtain ⟨u,v,_,l,j⟩ := w.pivot
    cases j
    obtain ⟨d,i,m,⟨x,b⟩,up,down⟩ := step _ _ _ l.symm (sub e (by simp))
    have ka : k-1 = a.length := by simp at len; omega
    rw [ka] at up down
    refine ⟨_,⟨s,x,w.append b.one⟩,?_,?_,alt.snoc up down,by rw [List.length_append,len]; rfl⟩
    · intro c hc
      rcases List.mem_append.mp hc with h|h
      · exact (mem_sdiff.mp (sub c h)).1
      · simpa [List.mem_singleton.mp h] using m
    · refine List.nodup_append.mpr ⟨nodup,by simp,?_⟩
      intro c hc y hy
      rw [List.mem_singleton.mp hy]
      exact fun eq => (mem_sdiff.mp (sub c hc)).2 (eq.symm ▸ i)

theorem lemma43_bound (G : Graph V E) (hn : 0 < Fintype.card V) (hk : 0 < k)
    (H : Finset E) (C : Finset (List E)) (cover : ∀ p, G.Trail H k p → p ∈ C) :
    H.card ≤ k * Fintype.card V + C.card := by
  classical
  let T := C.biUnion (fun p => p.take 1 |>.toFinset)
  have size : T.card ≤ C.card := by
    simpa using union_bound C (fun p => (p.take 1).toFinset) 1
      (fun p _ => (List.toFinset_card_le _).trans (by simp))
  by_contra! bad
  have := card_le_card_sdiff_add_card (s := H) (t := T)
  obtain ⟨p,w,sub,n,a,l⟩ := G.lemma42 (H := H \ T) hn hk (by omega)
  have pc := cover p ⟨w,fun d hd => (mem_sdiff.mp (sub d hd)).1,n,a,l⟩
  cases p with
  | nil => simp at l; omega
  | cons e p =>
    exact (mem_sdiff.mp (sub e (by simp))).2 (mem_biUnion.mpr ⟨_,pc,by simp⟩)

theorem lemma43 (G : Graph V E) (hn : 0 < Fintype.card V) (hk : 0 < k)
    (large : 2*k*Fintype.card V ≤ H.card) (C : Finset (List E))
    (cover : ∀ p, G.Trail H k p → p ∈ C) : k * Fintype.card V ≤ C.card := by
  have := G.lemma43_bound hn hk H C cover
  rw [mul_assoc] at large
  omega

end PartialEFT.Graph
