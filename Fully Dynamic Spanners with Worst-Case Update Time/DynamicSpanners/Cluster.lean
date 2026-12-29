import DynamicSpanners.Residual

namespace DynamicSpanners
open Finset
variable {V : Type*} [LinearOrder V] [Fintype V]

def centers (G : Graph V) (S : Finset V) (u : V) := first 1 (nbr G u ∩ S)

def Hits (G : Graph V) (S : Finset V) (d : ℕ) :=
  ∀ u, d < (nbr G u).card → (nbr G u ∩ S).Nonempty

theorem cluster {G : Graph V} {S : Finset V} {d : ℕ} (h : Hits G S d)
    {u v : V} (e : Adj G u v) (m : ¬Adj (B d G) u v) : (centers G S u).Nonempty := by
  rw [← card_pos, centers, first_size]
  exact lt_min (by decide) (card_pos.mpr (h u (omitted e m)))

theorem center_spec {G : Graph V} {S : Finset V} {u c : V} (h : c ∈ centers G S u) :
    Adj G u c ∧ c ∈ S := by
  obtain ⟨a,b⟩ := mem_inter.mp (first_sub _ _ h)
  exact ⟨mem_nbr.mp a,b⟩

def stars (G : Graph V) (S : Finset V) := rows (centers G S)

theorem stars_sub (G : Graph V) (S : Finset V) : Sub (stars G S) G := by
  intro u v e
  rcases e with e | e
  · exact (center_spec (mem_rows.mp e)).1
  · exact (center_spec (mem_rows.mp e)).1.rev

theorem stars_size (G : Graph V) (S : Finset V) : (stars G S).card ≤ Fintype.card V := by
  simpa only [stars, Nat.mul_one] using (rows_size (f := centers G S) (d := 1)
    fun u => by rw [centers, first_size]; exact min_le_left ..)

/-- Select a single arc, by the fixed lexicographic order. -/
def pick (E : Graph V) : Graph V :=
  (first 1 (E.image (toLex : V × V → V ×ₗ V))).image ofLex

omit [Fintype V] in
theorem pick_sub (E : Graph V) : pick E ⊆ E := by
  intro e he
  obtain ⟨x,hx,rfl⟩ := mem_image.mp he
  obtain ⟨y,hy,rfl⟩ := mem_image.mp (first_sub _ _ hx)
  exact hy

omit [Fintype V] in
theorem pick_one (E : Graph V) : (pick E).card ≤ 1 :=
  card_image_le.trans (by rw [first_size]; exact min_le_left ..)

omit [Fintype V] in
theorem picked {E : Graph V} (h : E.Nonempty) : (pick E).Nonempty := by
  rw [pick, image_nonempty, ← card_pos, first_size]
  exact lt_min (by decide) (card_pos.mpr (image_nonempty.mpr h))

def incoming (G : Graph V) (S : Finset V) (p : V × V) :=
  G.filter fun e => p.1 ∈ centers G S e.1 ∧ e.2 = p.2

def between (G : Graph V) (S : Finset V) (p : V × V) :=
  G.filter fun e => p.1 ∈ centers G S e.1 ∧ p.2 ∈ centers G S e.2 ∧ p.1 ≠ p.2

def A (G : Graph V) (S : Finset V) (keys : Graph V) (bucket : V × V → Graph V) :=
  stars G S ∪ keys.biUnion fun p => pick (bucket p)

def A3 (G : Graph V) (S : Finset V) := A G S (S ×ˢ univ) (incoming G S)
def A5 (G : Graph V) (S : Finset V) := A G S (S ×ˢ S) (between G S)

variable {G : Graph V} {S : Finset V} {K : Graph V} {f : V × V → Graph V}

theorem A_sub (h : ∀ p, f p ⊆ G) : Sub (A G S K f) G := by
  apply sub_union (stars_sub ..) (Sub.of_subset _)
  exact biUnion_subset.mpr fun p _ => (pick_sub _).trans (h p)

theorem A_size : (A G S K f).card ≤ Fintype.card V + K.card := by
  apply (card_union_le ..).trans
  apply Nat.add_le_add (stars_size ..)
  simpa only [Nat.mul_one] using (unionBound K (fun p => pick (f p)) 1 fun _ _ => pick_one _)

theorem spoke {x c : V} (h : c ∈ centers G S x) : Adj (A G S K f) x c :=
  .inl (mem_union.mpr (.inl (mem_rows.mpr h)))

theorem bridge {p : V × V} (hp : p ∈ K) (h : (f p).Nonempty) :
    ∃ x y, (x,y) ∈ f p ∧ Adj (A G S K f) x y := by
  obtain ⟨⟨x,y⟩,he⟩ := picked h
  exact ⟨x,y,pick_sub _ he, .inl (mem_union.mpr (.inr (mem_biUnion.mpr ⟨p,hp,he⟩)))⟩

variable {d : ℕ} {u v : V}

theorem lemma34 (h : Hits G S d) (e : (u,v) ∈ G) (m : ¬Adj (B d G) u v) :
    Within (A3 G S) 3 u v := by
  obtain ⟨i,hi⟩ := cluster h (.inl e) m
  have a : (incoming G S (i,v)).Nonempty := ⟨(u,v), mem_filter.mpr ⟨e,hi,rfl⟩⟩
  obtain ⟨x,y,r,b⟩ := bridge (G := G) (S := S) (K := S ×ˢ univ) (f := incoming G S)
    (p := (i,v)) (mem_product.mpr ⟨(center_spec hi).2, mem_univ _⟩) a
  obtain ⟨_,hx,eq⟩ := mem_filter.mp r
  change y = v at eq
  subst y
  exact ⟨3,le_rfl,.step (spoke hi) (.step (spoke hx).rev (.step b (.nil _)))⟩

theorem lemma35 (h : Hits G S d) (e : (u,v) ∈ G) (m : ¬Adj (B d G) u v) :
    Within (A5 G S) 5 u v := by
  obtain ⟨i,hi⟩ := cluster h (.inl e) m
  obtain ⟨j,hj⟩ := cluster h (.inr e) (fun q => m q.rev)
  by_cases eq : i = j
  · subst j
    exact ⟨2,by decide,.step (spoke hi) (.step (spoke hj).rev (.nil _))⟩
  have a : (between G S (i,j)).Nonempty := ⟨(u,v), mem_filter.mpr ⟨e,hi,hj,eq⟩⟩
  obtain ⟨x,y,r,b⟩ := bridge (G := G) (S := S) (K := S ×ˢ S) (f := between G S)
    (p := (i,j)) (mem_product.mpr ⟨(center_spec hi).2,(center_spec hj).2⟩) a
  obtain ⟨_,hx,hy,_⟩ := mem_filter.mp r
  exact ⟨5,le_rfl,.step (spoke hi) (.step (spoke hx).rev
    (.step b (.step (spoke hy) (.step (spoke hj).rev (.nil _)))))⟩

end DynamicSpanners
