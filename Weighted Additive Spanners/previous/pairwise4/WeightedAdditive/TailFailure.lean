import WeightedAdditive.TailGraph
open Finset
open scoped Classical
noncomputable section
namespace WA.TailExample
open N
variable {m : ℕ}
local notation "I" => Fin (m+1)
local notation "U" => N m
local notation "G" => graph m
local notation "H" => kept m

def label : U → ℝ
  | u i => D i
  | v i | tip i _ => 2*D i
  | _ => 0

theorem nextD {i j : I} (eq : j.val+1=i.val) : D i = 3*D j := by
  unfold D
  rw [← eq,pow_succ']

theorem lip : ∀ x y, s(x,y) ∈ (G).E → label y ≤ label x + (G).w s(x,y) := by
  have aux (x y : U) (h : Keep x y ∨ Lost x y) :
      label y ≤ label x + len x y ∧ label x ≤ label y + len x y := by
    rcases h with h|h
    · cases h with
      | spoke i j => simp only [label,len]; constructor <;> linarith [dp i]
      | first => norm_num [label,len,D]
      | sep i j eq => simp only [label,len,nextD eq]; constructor <;> linarith [dp j]
      | leaf i j => simp only [label,len]; constructor <;> linarith [dp i]
    cases h with | path i => simp only [label,len]; constructor <;> linarith [dp i]
  intro x y h
  change label y ≤ label x + len x y
  rcases mem_undirected.mp h with h|h
  · exact (aux _ _ h).1
  rw [sym]
  exact (aux _ _ h).2

theorem gap (i : I) : Path G H (u i) (v i) (D i) 1 {s(u i,v i)} {u i,v i} := by
  have e : s(u i,v i) ∈ (G).E := mem_undirected.mpr (.inl (.inr (.path i)))
  simpa only [graph,Sym2.lift_mk,len,miss,omitted,↓reduceIte] using (Path.single (F := H) e)

theorem along (i : I) :
    ∃ A Z, Path G H (u 0) (v i) (2*D i-1) (i.val+1) A Z := by
  induction i using Fin.induction with
  | zero =>
    rw [show 2*D (0 : I)-1 = D (0 : I) by norm_num [D]]
    exact ⟨_,_,gap _⟩
  | succ i ih =>
    obtain ⟨A,Z,q⟩ := ih
    have e : s(u i.succ,v i.castSucc) ∈ H := mem_undirected.mpr (.inl (.sep _ _ rfl))
    have bridge : Path G H (u i.succ) (v i.castSucc) (D i.castSucc) 0
        {s(u i.succ,v i.castSucc)} {u i.succ,v i.castSucc} := by
      simpa only [graph,Sym2.lift_mk,len,miss,e,↓reduceIte] using (Path.single (F := H) (sub e))
    have p := (q.append bridge.rev).append (gap i.succ)
    rw [show 2*D i.castSucc-1+D i.castSucc+D i.succ = 2*D i.succ-1 by
      rw [nextD (i := i.succ) (j := i.castSucc) rfl]; ring] at p
    exact ⟨_,_,p⟩

theorem geodesicPath (m : ℕ) : ∃ A Z, Path (graph m) (kept m) (u 0) (v (Fin.last m))
    (dist (graph m) (u 0) (v (Fin.last m))) (m+1) A Z := by
  obtain ⟨A,Z,q⟩ := along (Fin.last m)
  have le := potential label lip (exactRoute ⟨_,q.use q.sub⟩)
  have one : label (u (0 : Fin (m+1))) = 1 := by norm_num [label,D]
  rw [one] at le
  change 2*D (Fin.last m) ≤ _ at le
  have eq := le_antisymm q.lower (by linarith)
  rw [eq]
  exact ⟨_,_,q⟩

/-- Includes tails on every optimal walk with the indicated orientation. -/
def tails (m : ℕ) := univ.filter fun x : N m =>
  ∃ y a b, s(x,y) ∈ (graph m).E ∧ s(x,y) ∉ kept m ∧
    Can (graph m) (graph m).E (u 0) x a ∧ Can (graph m) (graph m).E y (v (Fin.last m)) b ∧
    a + len x y + b = dist (graph m) (u 0) (v (Fin.last m))

theorem forward {x : U} (h : x ∈ tails m) : ∃ i, x = u i := by
  obtain ⟨_,y,a,b,e,ne,p,q,eq⟩ := mem_filter.mp h
  rcases mem_undirected.mp e with (e|e)|(e|e)
  · exact (ne (mem_undirected.mpr (.inl e))).elim
  · cases e
    exact ⟨_,rfl⟩
  · exact (ne (mem_undirected.mpr (.inr e))).elim
  cases e with
  | path i =>
    have l := potential label lip p
    have r := potential label lip q
    obtain ⟨_,_,path⟩ := along (Fin.last m)
    have one : D (0 : I) = 1 := by norm_num [D]
    simp only [label,len,one] at l r eq
    linarith [dp i,path.lower]

theorem small : #(around H (tails m)) ≤ 2*(m+1)+1 := by
  have inc : around H (tails m) ⊆ insert extra (univ.image hub ∪ univ.image v) := by
    intro w hw
    obtain ⟨x,hx,e⟩ := mem_around.mp hw
    obtain ⟨i,rfl⟩ := forward hx
    have h := neighbors i (mem_nbr.mpr e)
    rcases mem_insert.mp h with rfl|h
    · unfold prev; split <;> simp
    exact mem_insert_of_mem (mem_union_left _ h)
  apply (card_le_card inc).trans
  apply (card_insert_le ..).trans
  have l : #(univ.image (@hub m)) ≤ m+1 := card_image_le.trans (by simp)
  have r : #(univ.image (@v m)) ≤ m+1 := card_image_le.trans (by simp)
  have t := card_union_le (univ.image (@hub m)) (univ.image (@v m))
  omega

theorem tailFailure (C cutoff : ℕ) :
    ∃ m : ℕ, cutoff < m ∧ Initialized (graph m) (kept m) (m+2) ∧
    (∃ A Z, Path (graph m) (kept m) (u 0) (v (Fin.last m))
      (dist (graph m) (u 0) (v (Fin.last m))) (m+1) A Z ∧ #(A \ kept m) = m+1) ∧
    C*#(around (kept m) (tails m)) < (m+1)*(m+2) := by
  let m := 3*C+cutoff+1
  obtain ⟨A,Z,p⟩ := geodesicPath m
  refine ⟨m,by unfold m; omega,init,⟨A,Z,p,p.exactCost (tight_dist _ _ _)⟩,?_⟩
  apply lt_of_le_of_lt (Nat.mul_le_mul_left C (small.trans
    (show 2*(m+1)+1 ≤ 3*(m+1) by omega)))
  rw [← mul_assoc,mul_comm (m+1)]
  exact Nat.mul_lt_mul_of_pos_right (by unfold m; omega) (by omega)


end WA.TailExample
