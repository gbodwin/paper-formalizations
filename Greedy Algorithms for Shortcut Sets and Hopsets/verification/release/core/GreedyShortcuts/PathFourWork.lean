import GreedyShortcuts.PathMedianWork

/-! A four-hop path construction with an explicit word-operation budget.
Each large interval is partitioned into blocks of its ceiling-logarithmic
size. The endpoint index is calculated arithmetically and the edge stream
is constructed by loops over vertices, endpoints and smaller intervals. -/
namespace GreedyShortcuts.PathOutput

open Finset PathBlocks PathFour

/-- Slots `2a` and `2a+1` are the endpoints of block `a`.
The endpoints can coincide at a singleton final block. -/
def endpoint (m b i : ℕ) : ℕ :=
  if i%2 = 0 then start b (i/2) else last m b (i/2)

@[simp] theorem endpoint_even (m b a : ℕ) : endpoint m b (2*a) = start b a := by
  have h₁ : (2*a)%2 = 0 := by omega
  have h₂ : (2*a)/2 = a := by omega
  simp [endpoint,h₁,h₂]

@[simp] theorem endpoint_odd (m b a : ℕ) : endpoint m b (2*a+1) = last m b a := by
  have h₂ : (2*a+1)/2 = a := by omega
  simp [endpoint,h₂]

private theorem endpoint_bounds {m b i : ℕ} (hb : 0 < b) (hi : i < 2*count m b) :
    start b (i/2) ≤ endpoint m b i ∧ endpoint m b i ≤ last m b (i/2) ∧ endpoint m b i < m := by
  have h := block_bounds m (i/2) hb (by omega : i/2 < count m b)
  unfold endpoint
  dsimp [last] at *
  split_ifs <;> omega

private theorem endpoint_mono {m b i j : ℕ} (hb : 0 < b) (hij : i ≤ j) (hj : j < 2*count m b) :
    endpoint m b i ≤ endpoint m b j := by
  have hi := endpoint_bounds hb (hij.trans_lt hj)
  have hj' := endpoint_bounds hb hj
  by_cases h : i/2 < j/2
  · exact hi.2.1.trans ((last_lt_next_start (m:=m) hb (by omega) h).le.trans hj'.1)
  · have he : i/2 = j/2 := by omega
    unfold endpoint
    split_ifs with hip hjp hjp
    · rw [he]
    · rw [he]
      exact hj'.1.trans hj'.2.1
    · exfalso
      omega
    · rw [he]

/-- Entry and exit edges are computed once per vertex of the current
interval. Each emitted address consists of the interval offset plus its
local block coordinate. -/
def spokesAt (offset m b : ℕ) : Program :=
  loop m (fun i => .localWork 24 (.seq
    (forward (offset+i) (offset+last m b (i/b)))
    (forward (offset+start b (i/b)) (offset+i))))

theorem spokesAt_work (offset m b : ℕ) : (spokesAt offset m b).work ≤ 1+64*m := by
  unfold spokesAt
  apply loop_work_le m 54
  intro i _
  simp [Program.work,forward_work]

private theorem spokesAt_sound {offset m b : ℕ} (hb : 0 < b) {e : ℕ × ℕ}
    (he : e ∈ (spokesAt offset m b).output) : offset ≤ e.1 ∧ e.1 < e.2 ∧ e.2 < offset+m := by
  obtain ⟨i,hi,h⟩ := (mem_loop _ _).mp he
  simp only [Program.output_localWork,Program.output_seq,List.mem_append,mem_forward] at h
  have hl := vertex_block hb hi
  obtain ⟨hd,rfl⟩ | ⟨hd,rfl⟩ := h
  · have hs := block_bounds m (i/b) hb hl.1
    have hlast : last m b (i/b) < m := by dsimp [last]; omega
    exact ⟨Nat.le_add_right _ _,hd,Nat.add_lt_add_left hlast _⟩
  · exact ⟨Nat.le_add_right _ _,hd,Nat.add_lt_add_left hi _⟩

private theorem exitAt_leg {offset m b i : ℕ} (hb : 0 < b) (hi : i < m) :
    Leg (spokesAt offset m b).output.toFinset (offset+i) (offset+last m b (i/b)) := by
  have hi' := (vertex_block hb hi).2.2
  have hle : i ≤ last m b (i/b) := by dsimp [last]; omega
  rcases hle.lt_or_eq with hlt | he
  · right
    apply List.mem_toFinset.mpr
    exact (mem_loop _ _).mpr ⟨i,hi,by
      simp only [Program.output_localWork,Program.output_seq,List.mem_append,mem_forward]
      exact Or.inl ⟨by omega,trivial⟩⟩
  · exact Or.inl (congrArg (offset+·) he)

private theorem entryAt_leg {offset m b i : ℕ} (hb : 0 < b) (hi : i < m) :
    Leg (spokesAt offset m b).output.toFinset (offset+start b (i/b)) (offset+i) := by
  rcases (vertex_block hb hi).2.1.lt_or_eq with hlt | he
  · right
    apply List.mem_toFinset.mpr
    exact (mem_loop _ _).mpr ⟨i,hi,by
      simp only [Program.output_localWork,Program.output_seq,List.mem_append,mem_forward]
      exact Or.inr ⟨by omega,trivial⟩⟩
  · exact Or.inl (congrArg (offset+·) he)

private def small (offset m : ℕ) : Program :=
  .localWork 8 (if m = 2 then .emit (offset,offset+1) else .done)

private theorem small_work (offset m : ℕ) : (small offset m).work = 10 := by
  unfold small
  split <;> rfl

private theorem small_sound {offset m : ℕ} {e : ℕ × ℕ} (he : e ∈ (small offset m).output) :
    offset ≤ e.1 ∧ e.1 < e.2 ∧ e.2 < offset+m := by
  unfold small at he
  rw [Program.output_localWork] at he
  split_ifs at he with h
  · have he' : e = (offset,offset+1) := by simpa only [Program.output_emit,List.mem_singleton] using he
    subst e
    omega
  · simp at he

private theorem small_route {offset m i j : ℕ} (hm : m ≤ 2) (hij : i ≤ j) (hj : j < m) :
    Route (small offset m).output.toFinset (offset+i) (offset+j) := by
  by_cases h : i = j
  · subst j
    exact route_refl _ _
  · have hi : i = 0 := by omega
    have hj' : j = 1 := by omega
    have hm' : m = 2 := by omega
    subst i
    subst j
    subst m
    refine ⟨offset,offset,offset,by simp [Leg],leg_refl _ _,leg_refl _ _,?_⟩
    exact Or.inr (by simp [small])

/-- Build a path network within `[offset, offset+m)` using at most `d`
partition levels. The top-level height is computed below. -/
def path : ℕ → ℕ → ℕ → Program
  | 0,offset,m => small offset m
  | d+1,offset,m => if m ≤ 2 then small offset m else
    let info := logarithm m
    let b := info.1
    let k := count m b
    .localWork (32+info.2) (.seq (spokesAt offset m b) (.seq
      (median (fun i => offset+endpoint m b i) (b+1) 0 (2*k))
      (loop k (fun a => path d (offset+start b a) (size m b a)))))

theorem count_le_size (m : ℕ) {b : ℕ} (hb : 0 < b) : count m b ≤ m := by
  unfold count
  exact (ceilDiv_le_iff_le_mul hb).mpr (by nlinarith)

theorem path_work (d offset m : ℕ) : (path d offset m).work ≤ 10+1024*m*(d+1) := by
  induction d generalizing offset m with
  | zero => rw [path,small_work]; omega
  | succ d ih =>
    rw [path]
    split_ifs with hm
    · rw [small_work]; omega
    · rw [logarithm_spec]
      let b := Nat.clog 2 m
      let k := count m b
      have hb : 0 < b := Nat.clog_pos (by decide) (by omega)
      have hbm : b ≤ m := (clog_lt_input (by omega)).le
      have hk : k ≤ m := count_le_size m hb
      have hkb : k*b ≤ m+b := count_mul_upper m b
      have hmid : 2*k*(b+1) ≤ 6*m := by nlinarith
      have hnet := median_work (fun i => offset+endpoint m b i) (b+1) 0 (2*k)
      have hs := spokesAt_work offset m b
      have hchildren : (loop k (fun a => path d (offset+start b a) (size m b a))).work ≤
          1+20*k+1024*m*(d+1) := by
        rw [loop_work]
        have hsum := Finset.sum_le_sum
          (s := range k) (fun a _ => ih (offset+start b a) (size m b a))
        simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_range,nsmul_eq_mul,
          ← Finset.mul_sum,← Finset.sum_mul,k,sizes_sum m hb] at hsum
        nlinarith
      change 32+8*(b+1) + ((spokesAt offset m b).work+
        ((median _ (b+1) 0 (2*k)).work+(loop k _).work+1)+1)+1 ≤ _
      nlinarith

theorem path_forward (d offset m : ℕ) {e : ℕ × ℕ} (he : e ∈ (path d offset m).output) :
    offset ≤ e.1 ∧ e.1 < e.2 ∧ e.2 < offset+m := by
  induction d generalizing offset m with
  | zero => exact small_sound he
  | succ d ih =>
    rw [path] at he
    split_ifs at he with hm
    · exact small_sound he
    · rw [logarithm_spec] at he
      let b := Nat.clog 2 m
      have hb : 0 < b := Nat.clog_pos (by decide) (by omega)
      simp only [Program.output_localWork,Program.output_seq,List.mem_append,mem_loop] at he
      rcases he with h | h | ⟨a,ha,h⟩
      · exact spokesAt_sound hb h
      · obtain ⟨q,hq,rfl,hlt⟩ := (mem_median _ _ _).mp h
        have hq' := PathMedian.edges_forward _ _ hq
        have ht := (endpoint_bounds hb (i:=q.2) hq'.2).2.2
        refine ⟨Nat.le_add_right _ _,hlt,?_⟩
        change offset+endpoint m b (0+q.2) < offset+m
        simpa only [Nat.zero_add] using Nat.add_lt_add_left ht offset
      · have hh := ih (offset+start b a) (size m b a) h
        have hs := block_bounds m a hb ha
        dsimp [size] at hh
        omega

theorem path_route (d offset m : ℕ) (hdepth : height m ≤ d) {i j : ℕ} (hij : i ≤ j) (hj : j < m) :
    Route (path d offset m).output.toFinset (offset+i) (offset+j) := by
  classical
  induction d generalizing offset m i j with
  | zero =>
    have hd : m ≤ 2 := (height_spec m).trans (by rw [show height m = 0 by omega]; rfl)
    exact small_route hd hij hj
  | succ d ih =>
    rw [path]
    split_ifs with hm
    · exact small_route hm hij hj
    · rw [logarithm_spec]
      let b := Nat.clog 2 m
      let k := count m b
      have hb : 0 < b := Nat.clog_pos (by decide) (by omega)
      have hib := vertex_block hb (hij.trans_lt hj)
      have hjb := vertex_block hb hj
      let N := median (fun h => offset+endpoint m b h) (b+1) 0 (2*k)
      let children := loop k (fun a => path d (offset+start b a) (size m b a))
      let out := (Program.seq (spokesAt offset m b) (Program.seq N children)).output.toFinset
      change Route out (offset+i) (offset+j)
      have hs : (spokesAt offset m b).output.toFinset ⊆ out := by
        intro e he
        simpa only [out,Program.output_seq,List.mem_toFinset,List.mem_append] using
          Or.inl (List.mem_toFinset.mp he)
      have hn : N.output.toFinset ⊆ out := by
        intro e he
        simpa only [out,Program.output_seq,List.mem_toFinset,List.mem_append] using
          Or.inr (Or.inl (List.mem_toFinset.mp he))
      by_cases hsblock : i/b=j/b
      · let a := i/b
        have hblock := block_bounds m a hb hib.1
        have hjs : start b a ≤ j := hib.2.1.trans hij
        have hjstop : j < stop m b a := by simpa only [a,hsblock] using hjb.2.2
        have hmon : height (size m b a) ≤ height b :=
          height_min (hblock.2.2.trans (height_spec b))
        have hd : height b ≤ d := by
          change height (Nat.clog 2 m) ≤ d
          rw [height_clog (by omega)] at hdepth
          exact Nat.le_of_succ_le_succ hdepth
        have his : start b a ≤ i := hib.2.1
        have hpath := ih (offset+start b a) (size m b a) (hmon.trans hd)
          (i:=i-start b a) (j:=j-start b a) (by omega) (by dsimp [size]; omega)
        have hsub : (path d (offset+start b a) (size m b a)).output.toFinset ⊆ out := by
          intro e he
          have h : e ∈ children.output := (mem_loop _ _).mpr ⟨a,hib.1,List.mem_toFinset.mp he⟩
          simpa only [out,Program.output_seq,List.mem_toFinset,List.mem_append] using Or.inr (Or.inr h)
        simpa only [Nat.add_assoc,Nat.add_sub_of_le his,Nat.add_sub_of_le hjs] using route_mono hsub hpath
      · have hlt : i/b < j/b := lt_of_le_of_ne (Nat.div_le_div_right hij) hsblock
        have hk : k ≤ m := count_le_size m hb
        have hpow : 2*k ≤ 2^(b+1) := by
          rw [pow_succ]
          have hle : m ≤ 2^b := Nat.le_pow_clog (b:=2) (by decide) m
          exact (Nat.mul_le_mul_left 2 (hk.trans hle)).trans_eq (Nat.mul_comm _ _)
        obtain ⟨z,hz₁,hz₂⟩ := median_two_legs (index:=fun h => offset+endpoint m b h) hpow
          (show 2*(i/b)+1 ≤ 2*(j/b) by omega) (by omega)
          (fun _ _ h₁ h₂ => Nat.add_le_add_left (endpoint_mono hb h₁ h₂) _)
        simp only [endpoint_even,endpoint_odd] at hz₁ hz₂
        exact ⟨offset+last m b (i/b),z,offset+start b (j/b),
          leg_mono hs (exitAt_leg hb (hij.trans_lt hj)),leg_mono hn hz₁,leg_mono hn hz₂,
          leg_mono hs (entryAt_leg hb hj)⟩

/-- Compute the exact recursion height while accounting for each call to
the ceiling-logarithm routine. -/
def heightWithWork (m : ℕ) : ℕ × ℕ :=
  if h : 2 < m then
    let info := logarithm m
    let next := heightWithWork info.1
    (next.1+1,16+info.2+next.2)
  else (0,8)
termination_by m
decreasing_by
  rw [logarithm_spec]
  exact clog_lt_input h

private theorem clog_le_half {m : ℕ} (hm : 2 < m) :
    Nat.clog 2 m ≤ (m+1)/2 := by
  have he := Nat.clog_of_one_lt (show 1 < (2:ℕ) by decide) (show 1 < m by omega)
  rw [show m+2-1 = m+1 by omega] at he
  have hsmall : Nat.clog 2 ((m+1)/2) < (m+1)/2 := by
    by_cases h : (m+1)/2 = 2
    · rw [h]
      decide
    · exact clog_lt_input (by omega)
  omega

theorem heightWithWork_spec (m : ℕ) :
    (heightWithWork m).1 = height m ∧ (heightWithWork m).2 ≤ 8+64*m := by
  rw [heightWithWork]
  split_ifs with hm
  · rw [logarithm_spec]
    let b := Nat.clog 2 m
    obtain ⟨he,hc⟩ := heightWithWork_spec b
    change (heightWithWork b).1+1 = height m ∧ 16+8*(b+1)+(heightWithWork b).2 ≤ 8+64*m
    exact ⟨he ▸ (height_clog hm).symm,by
      have hhalf : b ≤ (m+1)/2 := clog_le_half hm
      omega⟩
  · exact ⟨(height_zero (by omega)).symm,by omega⟩
termination_by m
decreasing_by exact clog_lt_input hm

/-- Generate the edge stream from the path length alone. -/
def generate (m : ℕ) : Program :=
  if m = 0 then .done else
    let info := heightWithWork m
    .localWork (8+info.2) (path info.1 0 m)

theorem generate_work (m : ℕ) : (generate m).work ≤ 1+1130*m*(height m+1) := by
  unfold generate
  split_ifs with hm
  · simp [Program.work,hm]
  · have hpath := path_work (heightWithWork m).1 0 m
    have hi := heightWithWork_spec m
    rw [hi.1] at hpath
    change 8+(heightWithWork m).2+(path (heightWithWork m).1 0 m).work+1 ≤ _
    rw [hi.1]
    have hp : 1 ≤ m := by omega
    nlinarith [Nat.mul_le_mul_left m (Nat.succ_pos (height m))]

theorem generate_forward (m : ℕ) {e : ℕ × ℕ} (he : e ∈ (generate m).output) :
    e.1 < e.2 ∧ e.2 < m := by
  unfold generate at he
  split_ifs at he
  · simp at he
  · have hp := path_forward (heightWithWork m).1 0 m he
    exact ⟨hp.2.1,by simpa only [Nat.zero_add] using hp.2.2⟩

theorem generate_route (m : ℕ) {i j : ℕ} (hij : i ≤ j) (hj : j < m) :
    Route (generate m).output.toFinset i j := by
  unfold generate
  split_ifs with hm
  · omega
  · simpa only [Program.output_localWork,Nat.zero_add] using
      path_route (heightWithWork m).1 0 m (heightWithWork_spec m).1.ge hij hj

theorem generate_size (m : ℕ) : (generate m).output.toFinset.card ≤ 1+1130*m*(height m+1) :=
  ((List.toFinset_card_le (generate m).output).trans (Program.length_output_le_work _)).trans (generate_work m)

theorem four_hop_path (m : ℕ) (i j : Fin m) (hij : i ≤ j) :
    ∃ walk : DirectedPaths.DWalk i j, LinearDistancePreservers.ConsistentTiebreaking.Allowed
      (fun u v => (u.val,v.val) ∈ (generate m).output.toFinset) walk ∧ walk.length ≤ 4 := by
  obtain ⟨p,hp,hp4⟩ := route_walk (generate m).output.toFinset
    (fun e he => generate_forward m (List.mem_toFinset.mp he)) i j (generate_route m hij j.isLt)
  refine ⟨p,DirectedPaths.allowed_mono ?_ hp,hp4⟩
  intro u v h
  exact (Finset.mem_filter.mp h).2

end GreedyShortcuts.PathOutput
