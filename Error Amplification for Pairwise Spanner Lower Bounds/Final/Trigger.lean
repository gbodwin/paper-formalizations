import Final.Chain
open SimpleGraph Finset Amplification
open scoped Classical
namespace Final
noncomputable section
variable {V : Type} {G : SimpleGraph V} {s t : V}
def und (A : Finset (V × V)) := A.image fun a => s(a.1,a.2)
theorem five {A : Finset (V × V)} (c : Chain G s t A) {x : V} {S : Finset V}
    (close : near G x S) : (incident (und A) S).card ≤ 5 := by
  let d := G.dist t x
  let B := (Finset.range 5).image (fun i => (d+i)-2)
  let T := A.filter fun a => G.dist a.1 t ∈ B
  have hit : incident (und A) S ⊆ und T := by
    intro e he
    obtain ⟨h,z,hz,mem⟩ := mem_filter.mp he
    obtain ⟨a,ha,rfl⟩ := mem_image.mp h
    refine mem_image.mpr ⟨a,mem_filter.mpr ⟨ha,?_⟩,rfl⟩
    have one : G.dist t z ≤ d+1 ∧ d ≤ G.dist t z+1 := by
      rcases close z hz with rfl|h
      · simp [d]
      · unfold d
        have := h.diff_dist_adj (u := t)
        omega
    have two : G.dist t a.1 ≤ d+2 ∧ d ≤ G.dist t a.1+2 := by
      rcases Sym2.mem_iff.mp mem with rfl|rfl
      · omega
      · have := (c.valid _ ha).diff_dist_adj (u := t)
        omega
    rw [dist_comm]
    exact mem_image.mpr ⟨G.dist t a.1 + 2 - d,mem_range.mpr (by omega),by omega⟩
  have hb : T.card ≤ B.card := card_le_card_of_injOn (fun a => G.dist a.1 t)
    (fun a ha => (mem_filter.mp ha).2) (c.unique.mono (by intro a ha; exact (mem_filter.mp ha).1))
  exact (card_le_card hit).trans (card_image_le.trans (hb.trans (card_image_le.trans (by simp))))

variable {F : V × V → Finset (V × V)} {P : Finset (V × V)} {x : V} {S : Finset V}
def residual (F : V × V → Finset (V × V)) (P : Finset (V × V)) :=
  P.biUnion fun q => und (F q)
def touched (F : V × V → Finset (V × V)) (P : Finset (V × V)) (S : Finset V) :=
  P.filter fun q => (incident (und (F q)) S).Nonempty
theorem progress (hF : ∀ q, Chain G q.1 q.2 (F q)) (close : near G x S) :
    (incident (residual F P) S).card ≤ (touched F P S).card * 5 := by
  have sub : incident (residual F P) S ⊆
      (touched F P S).biUnion (fun q => incident (und (F q)) S) := by
    intro a ha
    obtain ⟨ha,hx⟩ := mem_filter.mp ha
    obtain ⟨q,hq,hf⟩ := mem_biUnion.mp ha
    have he : a ∈ incident (und (F q)) S := mem_filter.mpr ⟨hf,hx⟩
    exact mem_biUnion.mpr ⟨q,mem_filter.mpr ⟨hq,a,he⟩,he⟩
  refine (card_le_card sub).trans (card_biUnion_le.trans ?_)
  exact (sum_le_sum fun q _ => five (hF q) close).trans (by simp)

theorem serve (hF : ∀ q, Chain G q.1 q.2 (F q)) (close : near G x S)
    {q : V × V} (hq : q ∈ touched F P S) :
    G.edist q.1 x + G.edist x q.2 ≤ G.edist q.1 q.2 + 2 := by
  obtain ⟨e,he⟩ := (mem_filter.mp hq).2
  obtain ⟨he,z,hz,mem⟩ := mem_filter.mp he
  obtain ⟨a,ha,rfl⟩ := mem_image.mp he
  apply (hF q).reroute a ha
  rcases Sym2.mem_iff.mp mem with rfl|rfl
  · exact Or.inl (close _ hz)
  · exact Or.inr (close _ hz)
end
end Final
