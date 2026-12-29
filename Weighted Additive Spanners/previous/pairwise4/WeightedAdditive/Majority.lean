import WeightedAdditive.Sequence
open Finset
open scoped Classical
noncomputable section
namespace WA
variable {V : Type} {G : Graph V} {F H A B : Ed V} {Z Y : Finset V}
  {x y z : V} {a b c : ℝ} {i j d : ℕ}

theorem twoWay (p : Path G F x y a i A Z) : ∃ u v l, Chain G F x y a i Z u v l ∧
    ∀ j < i, Can G G.E (v j) y (a-l j-weights G u v j) := by
  induction p with
  | nil x =>
    exact ⟨fun _ => x,fun _ => x,fun _ => 0,by constructor <;> intros <;> omega,by intros; omega⟩
  | @step r s t b m D T e q ih =>
    obtain ⟨u,v,l,h,tail⟩ := ih
    let L := fun j => G.w s(r,s) + l j
    have front : ∀ j < m, Can G G.E r (u j) (L j) :=
      fun j hj => (Can.edge e e).add (h.before j hj)
    have back : ∀ j < m, Can G G.E (u j) t (G.w s(r,s) + b - L j) :=
      fun j hj => (h.after j hj).weaken (by unfold L; linarith)
    have last : ∀ j < m, Can G G.E (v j) t (G.w s(r,s)+b-L j-weights G u v j) :=
      fun j hj => (tail j hj).weaken (by unfold L; linarith)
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
      exact ⟨u,v,L,⟨edge,front,back,nonneg,diff⟩,last⟩
    simp only [miss,he,↓reduceIte,Nat.one_add]
    refine ⟨prepend r u,prepend s v,prepend 0 L,⟨?_,?_,?_,?_,?_⟩,?_⟩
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
    · rintro (_|j) hj
      · exact (q.use q.sub).weaken (by simp [prepend,weights])
      exact last j (by omega)

variable {u v : ℕ → V} {l w : ℕ → ℝ} {k : ℕ}

def flipAt (i j : ℕ) := i-1-j

theorem Chain.backwards (h : Chain G F x y a i Z u v l)
    (tail : ∀ j < i, Can G G.E (v j) y (a-l j-weights G u v j)) :
    Chain G F y x a i Z (v ∘ flipAt i) (u ∘ flipAt i)
      (fun j => a-l (flipAt i j)-weights G u v (flipAt i j)) := by
  have lt : ∀ j < i, flipAt i j < i := by unfold flipAt; omega
  constructor
  · intro j hj
    obtain ⟨a,b,c,d⟩ := h.edges _ (lt j hj)
    exact ⟨b,a,by rw [Sym2.eq_swap]; exact c,by rw [Sym2.eq_swap]; exact d⟩
  · intro j hj
    exact (tail _ (lt j hj)).rev
  · intro j hj
    have e := (h.edges _ (lt j hj)).2.2.1
    exact ((h.before _ (lt j hj)).add (Can.edge e e)).rev.weaken (by unfold weights; linarith)
  · intro j hj
    obtain ⟨_,le,_,_,q⟩ := tail _ (lt j hj)
    exact q.nn.trans le
  · intro j hj
    have step := h.gap (flipAt i (j+1)) (by unfold flipAt; omega)
    rw [show flipAt i (j+1) + 1 = flipAt i j by unfold flipAt; omega] at step
    have eq : weights G (v ∘ flipAt i) (u ∘ flipAt i) j = weights G u v (flipAt i j) := by
      simp only [weights,Function.comp_apply,Sym2.eq_swap (a := v (flipAt i j))]
    rw [eq]
    linarith

theorem postFlip (u v : ℕ → V) (G : Graph V) (i : ℕ) :
    #((range i).filter (post (weights G u v) i)) ≤
    #((range i).filter (pre (weights G (v ∘ flipAt i) (u ∘ flipAt i)))) := by
  apply card_le_card_of_injOn (flipAt i)
  · intro j hj
    obtain ⟨h₁,h₂⟩ := mem_filter.mp hj
    have lt := mem_range.mp h₁
    refine mem_filter.mpr ⟨mem_range.mpr (by unfold flipAt; omega),?_⟩
    by_cases last : j+1 = i
    · exact .inl (by unfold flipAt; omega)
    right
    have step := h₂.resolve_left last
    simp only [weights,Function.comp_apply,
      show flipAt i (flipAt i j) = j by unfold flipAt; omega,
      show flipAt i (flipAt i j - 1) = j+1 by unfold flipAt; omega]
    rw [Sym2.eq_swap (a := v j),Sym2.eq_swap (a := v (j+1))]
    exact step
  intro j hj k hk eq
  have a := mem_range.mp (mem_filter.mp hj).1
  have b := mem_range.mp (mem_filter.mp hk).1
  unfold flipAt at eq
  omega

variable [Fintype V]

theorem preBound (hl : Light G F d) (h : Chain G F x y a i Z u v l)
    (tight : Tight G x y a) :
    #((range i).filter (pre (weights G u v)))*d ≤ 3*#(around F Z) := by
  let P := (range i).filter (pre (weights G u v))
  let T := around F Z
  let J := fun j r => if Shares G F u v r j then (1:ℕ) else 0
  have low (j : ℕ) (hj : j ∈ P) : d ≤ ∑ r ∈ T, J j r := by
    obtain ⟨hz,_,e,ne⟩ := h.edges j (mem_range.mp (mem_filter.mp hj).1)
    obtain ⟨R,hR,hr⟩ := hl.2 _ _ e ne
    have sub : R ⊆ T.filter (fun r => Shares G F u v r j) := by
      intro r hmem
      exact mem_filter.mpr ⟨mem_around.mpr ⟨_,hz,(hr r hmem).1⟩,hr r hmem⟩
    unfold J
    rw [← sum_filter]
    simpa [hR] using card_le_card sub
  have high (r : V) (_ : r ∈ T) : (∑ j ∈ P, J j r) ≤ 3 := by
    unfold J P
    rw [← sum_filter, filter_filter]
    simpa using lemma4 h tight hl.1 r
  calc
    _ = ∑ _ ∈ P, d := by simp [P]
    _ ≤ ∑ j ∈ P, ∑ r ∈ T, J j r := sum_le_sum low
    _ = ∑ r ∈ T, ∑ j ∈ P, J j r := sum_comm
    _ ≤ ∑ _ ∈ T, 3 := sum_le_sum high
    _ = _ := by simp [T,mul_comm]

/-- v5 proof by the favorable orientation. The union counted after reversal may change. -/
theorem majority5 (hl : Light G F d) (p : Path G F x y a i A Z) (h : Tight G x y a) :
    i*d ≤ 6*#(around F Z) := by
  by_cases hi : 0 < i
  swap
  · simp [Nat.eq_zero_of_not_pos hi]
  obtain ⟨u,v,l,hc,back⟩ := twoWay p
  rcases lemma3 (weights G u v) hi with m|m
  · have bound := preBound hl hc h
    have t := Nat.mul_le_mul_right d m.le
    rw [mul_assoc] at t
    omega
  have hm := m.trans_le (Nat.mul_le_mul_left _ (postFlip u v G i))
  have bound := preBound hl (hc.backwards back) (fun _ e => h _ e.rev)
  have t := Nat.mul_le_mul_right d hm.le
  rw [mul_assoc] at t
  omega

end WA
