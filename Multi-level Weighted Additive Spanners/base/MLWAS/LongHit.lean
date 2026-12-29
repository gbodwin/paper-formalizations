import MLWAS.ShortDraw
namespace MLWAS.Continuous.Cube
open Finset
noncomputable section
open scoped Classical
open Repair (hits bits imageOf avoids smallSets small_count small_mem pow_bits avoid_card
  hits_le in_avoid repeat_bound union_bound hubBits sample_size sample_sub Weights)
variable {V : Type} {G : Continuous.Graph V} {H F K : Edges V} {x y z : V}
  {S : Finset V} {d t i j : ℝ} {a b k c N : ℕ} {D : Trip G}

variable [Fintype V] {draw : Fin N → Sym2 V} {g : ℕ}

def ticketSet (draw : Fin N → Sym2 V) (D : Trip G) :=
  univ.filter fun i => draw i ∈ wide D

def heavySets (G : Continuous.Graph V) (draw : Fin N → Sym2 V) (k g : ℕ) :=
  ((trips G).image (ticketSet draw)).filter fun U => N*k ≤ 8*g*U.card

theorem cover_heavy (G : Continuous.Graph V) (draw : Fin N → Sym2 V)
    (hk : 0 < k) (g : ℕ) (hn : 0 < N) :
    ∃ M : Finset (Fin N), M.card*k ≤ hubBits V*(16*g) ∧
      ∀ A ∈ heavySets G draw k g, ∃ i ∈ M, i ∈ A := by
  let T := heavySets G draw k g
  rcases T.eq_empty_or_nonempty with h|h
  · exact ⟨∅,by simp,fun A m => by change A ∈ T at m; simp [h] at m⟩
  obtain ⟨A,ha,minimal⟩ := exists_min_image T Finset.card h
  have high := (mem_filter.mp ha).2
  have small : A.card ≤ N := (card_le_univ _).trans (by simp)
  have pos : 0 < A.card := by
    by_contra! low
    rw [Nat.eq_zero_of_le_zero low,mul_zero] at high
    exact (Nat.mul_pos hn hk).not_ge high
  have le : k ≤ 8*g := Nat.le_of_mul_le_mul_left (high.trans
    ((Nat.mul_le_mul_left _ small).trans_eq (Nat.mul_comm ..))) hn
  let u := (8*g)/k+1
  have lo : 8*g ≤ u*k := (Nat.lt_mul_div_succ (8*g) hk).le.trans_eq (mul_comm ..)
  have hi : u*k ≤ 16*g := by
    unfold u; rw [Nat.add_mul,one_mul]
    have := Nat.div_mul_le_self (8*g) k
    omega
  have valid : Fintype.card (Fin N) ≤ u*A.card := by
    rw [Fintype.card_fin]
    apply Nat.le_of_mul_le_mul_right _ hk
    exact high.trans ((Nat.mul_le_mul_right _ lo).trans_eq (by ring))
  obtain ⟨M,C,r,q,z⟩ := Repair.greedy minimal pos valid (Nat.succ_pos _) (hubBits V)
  have bound : 2^hubBits V*C.card < 2^hubBits V :=
    (z.trans ((card_filter_le ..).trans (card_image_le.trans (trip_count G)))).trans_lt (pow_bits _)
  have ce : C = ∅ := by
    by_contra ne
    exact bound.not_ge (Nat.le_mul_of_pos_right _ (card_pos.mpr (nonempty_iff_ne_empty.mpr ne)))
  exact ⟨M,(Nat.mul_le_mul_right _ q).trans (by rw [Nat.mul_assoc]; gcongr),
    fun A hA => r.2 _ hA (by simp [ce])⟩

def ends (e : Sym2 V) : Finset V := univ.filter fun v => v ∈ e
theorem two (e : Sym2 V) : (ends e).card ≤ 2 := by
  induction e using Sym2.ind with
  | _ x y =>
    have a : ends s(x,y) ⊆ {x,y} := by intro v; simp [ends]
    exact (card_le_card a).trans ((card_insert_le ..).trans (by simp))

def grow (G : Continuous.Graph V) (draw : Fin N → Sym2 V) (hk : 0 < k) (g : ℕ) (hn : 0 < N) :=
  (cover_heavy G draw hk g hn).choose.biUnion fun i =>
    (ends (draw i)).biUnion (tree G)

variable (hk : 0 < k) (hn : 0 < N)
theorem grow_sub : grow G draw hk g hn ⊆ G.E := by
  intro e he
  obtain ⟨_,_,m⟩ := mem_biUnion.mp he
  obtain ⟨z,_,n⟩ := mem_biUnion.mp m
  exact tree_sub G z n

theorem grow_size (sq : Fintype.card V ≤ k*k*k) :
    (grow G draw hk g hn).card ≤ hubBits V*(16*g)*(2*(k*k)) := by
  let M := (cover_heavy G draw hk g hn).choose
  have b : M.card*k ≤ hubBits V*(16*g) := (cover_heavy G draw hk g hn).choose_spec.1
  have a : (grow G draw hk g hn).card ≤ M.card*(2*Fintype.card V) := by
    apply card_biUnion_le.trans
    conv_rhs => rw [← smul_eq_mul]
    apply sum_le_card_nsmul
    intro i _
    apply card_biUnion_le.trans
    exact (sum_le_card_nsmul _ _ _ (fun z _ => tree_size G z)).trans (by
      rw [smul_eq_mul]; exact Nat.mul_le_mul_right _ (two _))
  exact a.trans ((Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 2 sq)).trans
    (by convert Nat.mul_le_mul_right (2*(k*k)) b using 1; ring))

theorem missed_light (m : Miss (grow G draw hk g hn) D) :
    8*g*hits draw (wide D) < N*k := by
  by_contra! high
  have eq : (ticketSet draw D).card = hits draw (wide D) := by
    unfold hits; congr 1; ext; simp [ticketSet]
  have a : ticketSet draw D ∈ heavySets G draw k g :=
    mem_filter.mpr ⟨mem_image_of_mem _ (trip_mem _),by rw [eq]; exact high⟩
  obtain ⟨i,hi,he⟩ := (cover_heavy G draw hk g hn).choose_spec.2 _ a
  obtain ⟨_,v,hv,t,l⟩ := mem_filter.mp (mem_filter.mp he).2
  have sub : tree G v ⊆ grow G draw hk g hn := fun _ h =>
    mem_biUnion.mpr ⟨i,hi,mem_biUnion.mpr ⟨v,mem_filter.mpr ⟨mem_univ _,hv⟩,h⟩⟩
  obtain ⟨_,le,p⟩ := l.left
  obtain ⟨_,lo,q⟩ := l.right
  obtain ⟨_,u,r⟩ := tree_path p.rev
  obtain ⟨_,w,s⟩ := tree_path q.rev
  exact m ⟨_,by linarith,(r.mono sub).append (s.mono sub).rev⟩

end
end MLWAS.Continuous.Cube

