import BlockBill

namespace ShortcutRAM.Queue
open GreedyShortcuts PathOutput PathFour PathBlocks
theorem spoke_eq (a m b : ℕ) (hb : 0 < b) (e : Pair) :
    e ∈ (spokesAt a m b).output ↔ spoke a m b e := by
  simp only [spokesAt,mem_loop,Program.output_localWork,Program.output_seq,List.mem_append,mem_forward]
  constructor
  · rintro ⟨i,hi,hi'⟩
    have h := vertex_block hb hi
    refine ⟨i/b,h.1,i-start b (i/b),by unfold size;omega,?_⟩
    rw [show a+start b (i/b)+(i-start b (i/b)) = a+i by omega]
    exact hi'.symm
  · rintro ⟨j,hj,t,ht,hed⟩
    have bd := block_bounds m j hb hj
    unfold size at ht
    have hi : start b j + t < stop m b j := by omega
    have div : (start b j+t)/b = j := Nat.div_eq_of_lt_le (Nat.le_add_right _ _)
      (hi.trans_le (min_le_left _ _))
    refine ⟨start b j+t,by omega,?_⟩
    rw [div,← Nat.add_assoc]
    exact hed.symm

def chainGoal (e x : Pair) := e ∈ (path (height x.2) x.1 x.2).output
def adjacent (m : ℕ) (e : Pair) := e.1+1=e.2 ∧ e.2<m

theorem branch (e : Pair) (a m n : ℕ) (hm : 2 < m) (hn : m ≤ n) :
    chainGoal e (a,m) ↔ (block n).localEdge (a,m) e ∨ ∃ y ∈ (block n).children (a,m), chainGoal e y := by
  let b := Nat.clog 2 m
  have hb : 0 < b := Nat.clog_pos (by decide) (by omega)
  have hn' := (count_le_size m hb).trans hn
  have hm' : m ≤ 2^b := (Nat.clog_le_iff_le_pow (by decide)).mp (Nat.le_refl b)
  have hc : 2 * count m b ≤ 2^(b+1) := by rw [pow_succ]; have := count_le_size m hb; omega
  have hmz : 2 * count m b ≤ 2*n := by omega
  have step : chainGoal e (a,m) ↔ e ∈ (path (height b+1) a m).output := by
    unfold chainGoal; dsimp only;rw [height_clog hm]
  rw [step,path,ite_eq_right (by omega : ¬m ≤ 2),logarithm_spec]
  simp only [Program.output_localWork,Program.output_seq,List.mem_append,mem_loop]
  change (_ ∨ _ ∨ ∃ j < count m b, e ∈ (path (height b) (a+start b j) (size m b j)).output)
    ↔ (spoke a m b e ∨ (mid (fun i => a+endpoint m b i)).run (2*n)
      ((mid (fun i => a+endpoint m b i)).keep (0,2*count m b)) e) ∨
      ∃ y ∈ chunks a m b, chainGoal e y
  rw [spoke_eq a m _ hb,median_fifo _ _ _ _ _ hmz hc,or_assoc]
  apply or_congr Iff.rfl
  apply or_congr Iff.rfl
  have eq (j : ℕ) (hj : j < count m b) :
      path (height b) (a+start b j) (size m b j) =
        path (height (size m b j)) (a+start b j) (size m b j) :=
    same_path _ _ _ _ (height_min ((block_bounds m j hb hj).2.2.trans (height_spec _))) le_rfl
  constructor
  · rintro ⟨j,hj,mem⟩
    rw [eq j hj] at mem
    exact ⟨_,(chunks_mem _ _ _ _).mpr ⟨j,hj,rfl⟩,mem⟩
  · rintro ⟨y,hy,h⟩
    obtain ⟨j,hj,rfl⟩ := (chunks_mem _ _ _ _).mp hy
    exact ⟨j,hj,by rw [eq j hj];exact h⟩

theorem block_law (m n : ℕ) (hm : m ≤ n) (e : Pair) (ne : ¬adjacent m e) :
    Law (block n) (fun x => x.1+x.2 ≤ m) (chainGoal e) e := by
  constructor
  · rintro ⟨a,k⟩ h _ mem
    have bd := path_forward _ _ _ mem
    simp [block] at *
    unfold adjacent at ne
    omega
  · rintro ⟨a,k⟩ h ha y hy
    change y ∈ chunks a k (Nat.clog 2 k) at hy
    obtain ⟨j,hj,rfl⟩ := (chunks_mem _ _ _ _).mp hy
    simp [block] at h ha
    have hb : 0 < Nat.clog 2 k := Nat.clog_pos (by decide) (by omega)
    have := block_bounds k j hb hj
    dsimp [size];omega
  · rintro ⟨a,k⟩ _ ha
    simp [block] at ha
    exact charge a k n ha
  · rintro ⟨a,k⟩ h ha
    simp [block] at h ha
    exact branch e a k n ha (by omega)
end ShortcutRAM.Queue
