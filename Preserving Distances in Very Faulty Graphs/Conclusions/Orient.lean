import VeryFaulty.WeightedLower
import VeryFaulty.Directed

namespace VeryFaulty.Digits
open Crossing Finset
variable {n k : ℕ}

/-- Reverse only right-spine arcs. The map on names is an involution,
so it applies equally to faults, subgraphs, and directed input graphs. -/
def turn (k : ℕ) (z : Fin n × Fin n) :=
  if k ≤ z.1.val ∧ k ≤ z.2.val then z.swap else z

theorem invol (k : ℕ) : Function.Involutive (turn (n := n) k) := by
  rintro ⟨x,y⟩
  simp [turn]
  split_ifs <;> simp_all

def orient (k : ℕ) (G : Edges (Fin n)) := G.image (turn k)
theorem switch (k : ℕ) {G : Edges (Fin n)} {z : Fin n × Fin n} :
    z ∈ orient k G ↔ turn k z ∈ G := by
  constructor
  · intro hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    rwa [invol k x]
  · intro h
    exact mem_image.mpr ⟨_,h,invol k _⟩

theorem roundtrip (k : ℕ) (G : Edges (Fin n)) : orient k (orient k G) = G := by
  ext z
  rw [switch,switch,invol k z]

theorem osize (k : ℕ) (G : Edges (Fin n)) : (orient k G).card = G.card :=
  card_image_of_injective _ (invol k).injective

theorem olift (k : ℕ) {G H : Edges (Fin n)} (sub : H ⊆ G) :
    orient k H ⊆ orient k G := image_mono _ sub

noncomputable def wt (k : ℕ) (w : Cost (Fin n)) : Fin n × Fin n → ℝ := fun z => w (turn k z)

theorem forget {s t : Fin n} {G : Edges (Fin n)} {w : Cost (Fin n)}
    {a : Weighted.D} (p : Weighted.Directed.Path G (wt k w) s t a) :
    ∃ b, Walk (orient k G) w s t b ∧ (ofLex a).1 = (b : ℝ) := by
  induction p with
  | nil => exact ⟨0,.nil,by change (0 : ℝ) = _; simp⟩
  | @step x y a _ he ih =>
    obtain ⟨b,r,hb⟩ := ih
    have hx : turn k (x,y) ∈ orient k G := mem_image_of_mem _ he
    refine ⟨b + w (turn k (x,y)),?_,?_⟩
    · unfold turn at hx ⊢
      split at hx
      next h => rw [ite_eq_left h]; exact r.backward hx
      next h => rw [ite_eq_right h]; exact r.forward hx
    · change (ofLex a).1 + ↑(w (turn k (x,y))) = _
      rw [hb,Nat.cast_add]

theorem unorient {s t : Fin n} {H F : Edges (Fin n)} {w : Cost (Fin n)} {b : ℕ}
    (p : Weighted.Within Prod.mk (H \ orient k F) (wt k w) s t b) :
    Within (orient k H \ F) w s t b := by
  obtain ⟨_,p,hp⟩ := p
  obtain ⟨d,r,hd⟩ := forget p
  rw [hd] at hp
  refine ⟨d,r.mono ?_,by exact_mod_cast hp⟩
  intro z hz
  rw [switch,mem_sdiff, switch,invol k z] at hz
  exact mem_sdiff.mpr ⟨(switch k).mpr hz.1,hz.2⟩

abbrev DNear {n : ℕ} (G : Edges (Fin n)) (w : Cost (Fin n)) (k : ℕ)
    (s t : Fin n) (b : ℕ) := Weighted.Within Prod.mk G (wt k w) s t b

theorem link {G : Edges (Fin n)} {w : Cost (Fin n)} {s x t : Fin n} {a b : ℕ}
    (p : DNear G w k s x a) (q : DNear G w k x t b) :
    DNear G w k s t (a+b) := by
  obtain ⟨_,r,hr⟩ := p
  obtain ⟨_,l,hl⟩ := q
  exact ⟨_,r.join l,by rw [Nat.cast_add]; exact add_le_add hr hl⟩

theorem arc {G F : Edges (Fin n)} (w : Cost (Fin n)) {x y : Fin n}
    (he : turn k (x,y) ∈ G \ F) :
    DNear (orient k G \ orient k F) w k x y (w (turn k (x,y))) := by
  have h : (x,y) ∈ orient k G \ orient k F := by rwa [mem_sdiff,switch,switch,← mem_sdiff]
  exact ⟨_,Weighted.Route.step .nil h,by rw [zero_add]; exact le_rfl⟩

theorem reach (h : 2*k ≤ n) (hk : 0 < k) (two : Bool) (B : Bits k)
    (w : Cost (Fin n)) (left : ∀ u v, w (L h u,L h v) = 0)
    (right : ∀ u v, w (R h u,R h v) = 0)
    (i j : Fin k) (bij : B (i,j) = true) :
    DNear (orient k (graph h two B) \ orient k (faults n two i j)) w k
      (L h (zero hk)) (target h hk two j) (w (L h i,R h j)) := by
  let G := orient k (graph h two B) \ orient k (faults n two i j)
  have pl (u : Fin k) (hu : u ≤ i) : DNear G w k (L h (zero hk)) (L h u) 0 := by
    obtain ⟨u,hu'⟩ := u
    induction u with
    | zero => exact ⟨_,.nil,by rw [Nat.cast_zero]; exact le_rfl⟩
    | succ u ih =>
      change u+1 ≤ i.val at hu
      let a : Fin k := ⟨u,by omega⟩
      let b : Fin k := ⟨u+1,hu'⟩
      have t : turn k (L h a,L h b) = (L h a,L h b) := by simp [turn,L,not_le.mpr a.isLt]
      have e : turn k (L h a,L h b) ∈ graph h two B \ faults n two i j := by
        rw [t,mem_sdiff,Crossing.mem]
        refine ⟨.inl ?_,?_⟩
        · simp [L,a,b,Spine,hu']
        · cases two <;> simp [faults,cut,L,a,b] <;> omega
      have l := arc w e
      rw [t,left] at l
      exact link (ih a.isLt (by change u ≤ i.val; omega)) l
  have pr (v : Fin k) (hv : v ≤ j) : DNear G w k (R h v) (target h hk two v) 0 := by
    cases two with
    | false => exact ⟨_,.nil,by rw [Nat.cast_zero]; exact le_rfl⟩
    | true =>
      obtain ⟨v,hv'⟩ := v
      induction v with
      | zero => exact ⟨_,.nil,by rw [Nat.cast_zero]; exact le_rfl⟩
      | succ v ih =>
        change v+1 ≤ j.val at hv
        let a : Fin k := ⟨v,by omega⟩
        let b : Fin k := ⟨v+1,hv'⟩
        have t : turn k (R h b,R h a) = (R h a,R h b) := by simp [turn,R]
        have e : turn k (R h b,R h a) ∈ graph h true B \ faults n true i j := by
          rw [t,mem_sdiff,Crossing.mem]
          refine ⟨.inr (.inl ⟨rfl,?_⟩),?_⟩
          · simp [R,a,b,Spine]; omega
          · simp [faults,cut,R,a,b]; omega
        have l := arc w e
        rw [t,right] at l
        exact link l (ih a.isLt (by change v ≤ j.val; omega))
  have t : turn k (L h i,R h j) = (L h i,R h j) := by simp [turn,L,not_le.mpr i.isLt]
  have e : turn k (L h i,R h j) ∈ graph h two B \ faults n two i j := by
    rw [t,mem_sdiff,Crossing.mem]
    exact ⟨.inr (.inr ⟨i,j,rfl,rfl,bij⟩),by cases two <;> simp [faults,cut,L,R]⟩
  have l := arc w e
  rw [t] at l
  simpa only [zero_add,add_zero] using link (link (pl i le_rfl) l) (pr j le_rfl)

/-- Abstract, lines 36–40. Directed lower bound with actual arc failures. -/
theorem directed_edges (n f : ℕ) (hn : 2 ≤ n) (hf : 2 ≤ f) :
    ∃ (G : Edges (Fin n)) (w : Fin n × Fin n → ℝ) (s t : Fin n),
      (∀ z, 0 ≤ w z) ∧ (∀ x, (x,x) ∉ G) ∧ s ≠ t ∧
      ∀ H, Weighted.FT Prod.mk G H w {(s,t)} f → (n/2)^2 ≤ H.card := by
  let k := n/2
  have h : 2*k ≤ n := by unfold k; omega
  have hk : 0 < k := by unfold k; omega
  let B : Bits k := fun _ => true
  refine ⟨orient k (graph h true B),wt k (cost k),L h (zero hk),R h (zero hk),
    fun _ => Nat.cast_nonneg _,?_,by simp [L,R,zero,Fin.ext_iff]; omega,?_⟩
  · intro x hx
    rw [switch] at hx
    have : turn k (x,x) = (x,x) := by simp [turn]
    rw [this] at hx
    exact lt_irrefl _ (simple hx)
  intro H ok
  have sub := olift k ok.1
  rw [roundtrip] at sub
  have pay : k*(univ : Finset (Fin k)).card ≤ (orient k H).card := by
    apply count_cross h
    intro i j _
    have path := reach h hk true B (cost k) (by simp [cost,L]) (by simp [cost,R]) i j rfl
    have near := (ok.2 (olift k (fault_sub h true B i j))
      (by rw [osize]; exact (fault_card n true i j).trans hf)
      (mem_singleton_self _) _).mpr path
    apply separates h hk true B i j _ sub
    simpa [target,cost,L,R,price] using unorient near
  simpa [osize,k,pow_two] using pay

end VeryFaulty.Digits
