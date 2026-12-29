import WeightedAdditive.Light
open Finset
open scoped Classical
noncomputable section
namespace WA
variable {V : Type} {G : Graph V} {F H A B : Ed V} {Z Y : Finset V}
  {x y z : V} {a b c : ℝ} {i j d : ℕ}

def weights (G : Graph V) (u v : ℕ → V) (j : ℕ) := G.w s(u j,v j)

/-- Zero-based missing-edge sequence, with costs to the tails in the original walk. -/
structure Chain (G : Graph V) (F : Ed V) (x y : V) (a : ℝ) (i : ℕ) (Z : Finset V)
    (u v : ℕ → V) (l : ℕ → ℝ) : Prop where
  edges : ∀ j < i, u j ∈ Z ∧ v j ∈ Z ∧ s(u j,v j) ∈ G.E ∧ s(u j,v j) ∉ F
  before : ∀ j < i, Can G G.E x (u j) (l j)
  after : ∀ j < i, Can G G.E (u j) y (a - l j)
  nn : ∀ j < i, 0 ≤ l j
  gap : ∀ j, j+1 < i → l j + weights G u v j ≤ l (j+1)

def prepend {α : Type} (a : α) (u : ℕ → α) : ℕ → α
  | 0 => a
  | k+1 => u k

theorem chain (p : Path G F x y a i A Z) : ∃ u v l, Chain G F x y a i Z u v l := by
  induction p with
  | nil x =>
    exact ⟨fun _ => x,fun _ => x,fun _ => 0,by constructor <;> intros <;> omega⟩
  | @step r s t b m D T e q ih =>
    obtain ⟨u,v,l,h⟩ := ih
    let L := fun j => G.w s(r,s) + l j
    have front : ∀ j < m, Can G G.E r (u j) (L j) :=
      fun j hj => (Can.edge e e).add (h.before j hj)
    have back : ∀ j < m, Can G G.E (u j) t (G.w s(r,s) + b - L j) :=
      fun j hj => (h.after j hj).weaken (by unfold L; linarith)
    have nonneg : ∀ j < m, 0 ≤ L j :=
      fun j hj => add_nonneg (G.pos _ e).le (h.nn j hj)
    have diff : ∀ j, j+1 < m → L j + weights G u v j ≤ L (j+1) :=
      fun j hj => by unfold L; linarith [h.gap j hj]
    have edge : ∀ j < m, u j ∈ insert r T ∧ v j ∈ insert r T ∧
        s(u j,v j) ∈ G.E ∧ s(u j,v j) ∉ F := by
      intro j hj
      obtain ⟨hu,hv,he⟩ := h.edges j hj
      exact ⟨mem_insert_of_mem hu,mem_insert_of_mem hv,he⟩
    by_cases he : s(r,s) ∈ F
    · simp only [miss,he,↓reduceIte,zero_add]
      exact ⟨u,v,L,edge,front,back,nonneg,diff⟩
    simp only [miss,he,↓reduceIte,Nat.one_add]
    refine ⟨prepend r u,prepend s v,prepend 0 L,?_,?_,?_,?_,?_⟩
    · rintro (_|j) hj
      · exact ⟨mem_insert_self ..,mem_insert_of_mem q.ends.1,e,he⟩
      exact edge j (by omega)
    · rintro (_|j) hj
      · exact Can.refl ..
      exact front j (by omega)
    · rintro (_|j) hj
      · exact ((Can.edge e e).add (q.use q.sub)).weaken (by simp [prepend])
      exact back j (by omega)
    · rintro (_|j) hj
      · exact le_rfl
      exact nonneg j (by omega)
    · rintro (_|j) hj
      · change 0 + G.w s(r,s) ≤ G.w s(r,s) + l 0
        linarith [h.nn 0 (by omega)]
      exact diff j (by omega)

variable {u v : ℕ → V} {l w : ℕ → ℝ} {k : ℕ}

theorem Chain.increase (h : Chain G F x y a i Z u v l) (hj : j < k) (hk : k < i) :
    l j < l k := by
  induction k with
  | zero => omega
  | succ k ih =>
    have step : l k < l (k+1) := by
      have pos : 0 < weights G u v k := G.pos _ (h.edges k (by omega)).2.2.1
      linarith [h.gap k hk]
    by_cases he : j = k
    · exact he ▸ step
    exact (ih (by omega) (by omega)).trans step

theorem Chain.interval (h : Chain G F x y a i Z u v l) (hj : j ≤ k) (hk : k < i) :
    (∑ t ∈ range k, weights G u v t) - (∑ t ∈ range j, weights G u v t) ≤ l k - l j := by
  induction k with
  | zero => obtain rfl := Nat.eq_zero_of_le_zero hj; simp
  | succ k ih =>
    by_cases he : j = k+1
    · subst j; simp
    rw [sum_range_succ]
    linarith [ih (by omega) (by omega),h.gap k hk]

def Shares (G : Graph V) (F : Ed V) (u v : ℕ → V) (r : V) (j : ℕ) :=
  s(u j,r) ∈ F ∧ G.w s(u j,r) ≤ weights G u v j

theorem shortcut (h : Chain G F x y a i Z u v l) (tight : Tight G x y a)
    (sub : F ⊆ G.E) (hj : j < k) (hk : k < i) (ej : Shares G F u v z j)
    (ek : Shares G F u v z k) : l k - (l j + weights G u v j) ≤ weights G u v k := by
  have e := (Can.edge (sub ej.1) (sub ej.1)).add (Can.edge (sub ek.1) (sub ek.1)).rev
  have q := tight _ (((h.before j (by omega)).add e).add (h.after k hk))
  linarith [ej.2,ek.2]

/-- v5 Lemma 2. Difference of prefix sums excludes the two endpoint edges. -/
theorem lemma2 (h : Chain G F x y a i Z u v l) (tight : Tight G x y a)
    (sub : F ⊆ G.E) (hj : j < k) (hk : k < i) (ej : Shares G F u v z j)
    (ek : Shares G F u v z k) :
    (∑ t ∈ range k, weights G u v t) - (∑ t ∈ range (j+1), weights G u v t) ≤
      weights G u v k := by
  have bound := h.interval hj.le hk
  rw [sum_range_succ]
  linarith [shortcut h tight sub hj hk ej ek]

def pre (w : ℕ → ℝ) (j : ℕ) := j = 0 ∨ w j ≤ w (j-1)
def post (w : ℕ → ℝ) (i j : ℕ) := j+1 = i ∨ w j ≤ w (j+1)

theorem lemma3 (w : ℕ → ℝ) (hi : 0 < i) :
    i < 2*#((range i).filter (pre w)) ∨ i < 2*#((range i).filter (post w i)) := by
  let B := (range i).filter (post w i)
  have last : i-1 ∈ B := mem_filter.mpr ⟨mem_range.mpr (by omega),.inl (by omega)⟩
  have ct : #((range i).filter fun t => ¬pre w t) ≤ #(B.erase (i-1)) := by
    apply card_le_card_of_injOn (fun j => j-1)
    · intro j hj
      obtain ⟨hr,hp⟩ := mem_filter.mp hj
      obtain ⟨ne,lt⟩ := not_or.mp hp
      have := mem_range.mp hr
      change j-1 ∈ B.erase (i-1)
      refine mem_erase.mpr ⟨by omega,mem_filter.mpr ⟨mem_range.mpr (by omega),.inr ?_⟩⟩
      rw [Nat.sub_add_cancel (by omega : 1 ≤ j)]
      exact le_of_not_ge lt
    intro j hj k hk eq
    have a := (not_or.mp (mem_filter.mp hj).2).1
    have b := (not_or.mp (mem_filter.mp hk).2).1
    dsimp at eq
    omega
  rw [card_erase_of_mem last] at ct
  have hs := card_filter_add_card_filter_not (s := range i) (pre w)
  rw [card_range] at hs
  have := card_pos.mpr (show B.Nonempty from ⟨_,last⟩)
  change _ ∨ i < 2*#B
  omega

theorem lemma4 (h : Chain G F x y a i Z u v l) (tight : Tight G x y a)
    (sub : F ⊆ G.E) (r : V) :
    #((range i).filter fun j => pre (weights G u v) j ∧ Shares G F u v r j) ≤ 3 := by
  let B := (range i).filter fun j => pre (weights G u v) j ∧ Shares G F u v r j
  change #B ≤ 3
  rcases B.eq_empty_or_nonempty with h0|hn
  · simp [h0]
  obtain ⟨m,hm,minm⟩ := exists_min_image B id hn
  apply le_trans _ (show #(range 3) ≤ 3 by simp)
  apply card_le_card_of_injOn (fun j => j-m)
  · intro k hk
    have mlt : m ≤ k := minm _ hk
    apply mem_range.mpr
    change k-m < 3
    by_contra hlt
    obtain ⟨hi,light,ek⟩ := mem_filter.mp hk
    have ki := mem_range.mp hi
    have lb := light.resolve_left (by omega)
    have l1 := h.increase (j := m+1) (k := k-1) (by omega) (by omega)
    have l2 := h.gap (k-1) (by omega)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ k)] at l2
    have le := shortcut h tight sub (by omega : m < k) ki (mem_filter.mp hm).2.2 ek
    linarith [h.gap m (by omega)]
  intro j hj k hk eq
  have a : m ≤ j := minm _ hj
  have b : m ≤ k := minm _ hk
  dsimp at eq
  omega

end WA
