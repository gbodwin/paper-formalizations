import EpicFail.TrailBound

noncomputable section
namespace EpicFail.Odd
variable {V : Type*} [DecidableEq V] {H : Edges V} {B : Blocks V}
  {x y z u v : V} {l t : List V} {a b e : Sym2 V} {i j k m n : ℕ}

theorem in_partners : a ∈ partners B b ↔ (b,a) ∈ B ∨ (a,b) ∈ B := by
  rw [partners,Finset.mem_union,Three.mem_row]
  apply or_congr_right
  constructor
  · intro h
    obtain ⟨⟨c,d⟩,hp,rfl⟩ := Finset.mem_image.mp h
    obtain ⟨hh,rfl⟩ := Finset.mem_filter.mp hp
    exact hh
  · exact fun h => Finset.mem_image.mpr ⟨(a,b),Finset.mem_filter.mpr ⟨h,rfl⟩,rfl⟩

theorem not_partner (h : ∀ x ∈ l, x ∉ forbidden B a) (he : b ∈ edges u l) :
    b ∉ partners B a := by
  obtain ⟨x,hx,hb⟩ := edges_end he
  exact fun hp => h x hx (Finset.mem_biUnion.mpr ⟨b,hp,Sym2.mem_toFinset.mpr hb⟩)

theorem chain_free (no : ∀ e, (e,e) ∉ B) (ch : chain B u l)
    (ha : a ∈ edges u l) (hb : b ∈ edges u l) : (a,b) ∉ B := by
  induction l generalizing u with
  | nil => simp [edges] at ha
  | cons v l ih =>
    rw [chain] at ch
    rw [edges,List.mem_cons] at ha hb
    rcases ha with rfl|ha <;> rcases hb with rfl|hb
    · exact no _
    · exact fun h => not_partner ch.1 hb (in_partners.mpr (.inl h))
    · exact fun h => not_partner ch.1 ha (in_partners.mpr (.inr h))
    · exact ih ch.2 ha hb

omit [DecidableEq V] in
theorem last_mem (u : V) (l : List V) : l.getLastD u ∈ u::l := by
  induction l generalizing u with
  | nil => simp
  | cons v l ih => rw [List.getLastD_cons]; exact List.mem_cons_of_mem _ (ih _)

theorem last_unique (ch : chain B u l) (he : l.getLastD u ∈ e)
    (ha : a ∈ edges u l) (hb : b ∈ edges u l) (pa : (e,a) ∈ B) (pb : (e,b) ∈ B) :
    a = b := by
  induction l generalizing u with
  | nil => simp [edges] at ha
  | cons v l ih =>
    rw [chain] at ch
    rw [List.getLastD_cons] at he
    rw [edges,List.mem_cons] at ha hb
    by_cases empty : l = []
    · subst l; simp [edges] at ha hb; exact ha.trans hb.symm
    have hmem : l.getLastD v ∈ l := by
      cases l with
      | nil => contradiction
      | cons w l => rw [List.getLastD_cons]; exact last_mem w l
    have no : (e,s(u,v)) ∉ B := fun h => ch.1 _ hmem
      (Finset.mem_biUnion.mpr ⟨e,in_partners.mpr (.inr h),Sym2.mem_toFinset.mpr he⟩)
    exact ih ch.2 he (ha.resolve_left (by intro eq; exact no (eq ▸ pa)))
      (hb.resolve_left (by intro eq; exact no (eq ▸ pb)))

theorem extended (no : ∀ e, (e,e) ∉ B) (ch : chain B u l)
    (hn : (u::l).Nodup) (inc : ∀ a ∈ edges u l, a ∈ H)
    (he : s(l.getLastD u,x) ∈ H) (fresh : s(l.getLastD u,x) ∉ edges u l) :
    Short H B u x (l.length+1) (l ++ [x]) := by
  have eq : edges u (l ++ [x]) = edges u l ++ [s(l.getLastD u,x)] := by
    rw [edges_append]; rfl
  refine ⟨by simp,List.getLastD_concat,?_,?_,?_⟩
  · rw [eq,List.nodup_append_comm,List.singleton_append,List.nodup_cons]
    exact ⟨fresh,edge_nodup hn⟩
  · rw [eq]; intro a ha
    simp only [List.mem_append,List.mem_singleton] at ha
    exact ha.elim (inc a) (fun h => h.symm ▸ he)
  · rw [eq]
    intro a ha b hb c hc pb pc
    simp only [List.mem_append,List.mem_singleton] at ha hb hc
    rcases ha with ha|rfl
    · exact (hb.resolve_left (fun h => chain_free no ch ha h pb)).trans
        (hc.resolve_left (fun h => chain_free no ch ha h pc)).symm
    · exact last_unique ch (by simp)
        (hb.resolve_right (by rintro rfl; exact no _ pb))
        (hc.resolve_right (by rintro rfl; exact no _ pc)) pb pc

end EpicFail.Odd
