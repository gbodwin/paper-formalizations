import GreedyShortcuts.PathFourWork

/-! Output-sensitive accounting by distinct edges. Each recursive interval
charges its work to exits into the last vertex of a nonfinal block.
A descendant in that block can never use its outer right endpoint for
this charge. The proof does not count repeated records as distinct edges. -/
namespace GreedyShortcuts.PathOutput

open Finset PathBlocks PathFour

private def chargedExits (offset m b : ℕ) : Finset (ℕ × ℕ) :=
  ((range (count m b-1)) ×ˢ (range (b-1))).image
    (fun p => (offset+start b p.1+p.2,offset+last m b p.1))

private theorem charge_mem {offset m b : ℕ} {e : ℕ × ℕ} :
    e ∈ chargedExits offset m b ↔
      ∃ a < count m b-1, ∃ i < b-1, e = (offset+start b a+i,offset+last m b a) := by
  constructor
  · rintro h
    obtain ⟨⟨a,i⟩,hm,rfl⟩ := mem_image.mp h
    exact ⟨a,mem_range.mp (mem_product.mp hm).1,i,mem_range.mp (mem_product.mp hm).2,rfl⟩
  · rintro ⟨a,ha,i,hi,rfl⟩
    exact mem_image.mpr ⟨(a,i),mem_product.mpr ⟨mem_range.mpr ha,mem_range.mpr hi⟩,rfl⟩

private theorem nonfinal_block {m b a : ℕ} (hb : 0 < b) (ha : a < count m b-1) :
    stop m b a = (a+1)*b ∧ (a+1)*b < m := by
  have hs := (index_iff m (a+1) hb).mp (by omega)
  exact ⟨min_eq_left hs.le,hs⟩

private theorem charge_card (offset m b : ℕ) (hb : 0 < b) :
    (chargedExits offset m b).card = (count m b-1)*(b-1) := by
  unfold chargedExits
  rw [Finset.card_image_of_injOn,Finset.card_product,Finset.card_range,Finset.card_range]
  intro a ha c hc he
  have ha' := nonfinal_block hb (mem_range.mp (mem_product.mp (Finset.mem_coe.mp ha)).1)
  have hc' := nonfinal_block hb (mem_range.mp (mem_product.mp (Finset.mem_coe.mp hc)).1)
  have ht : offset+last m b a.1 = offset+last m b c.1 := congrArg Prod.snd he
  have hcancel := Nat.eq_of_mul_eq_mul_right hb (show (a.1+1)*b = (c.1+1)*b from by
    dsimp [last] at ht
    have ha₀ : 0 < (a.1+1)*b := Nat.mul_pos (by omega) hb
    have hc₀ : 0 < (c.1+1)*b := Nat.mul_pos (by omega) hb
    omega)
  have hi : a.1 = c.1 := by omega
  refine Prod.ext hi ?_
  have hs : offset+start b a.1+a.2 = offset+start b c.1+c.2 := congrArg Prod.fst he
  rw [hi] at hs
  omega

private theorem charge_to_spokes (offset m b : ℕ) (hb : 0 < b) :
    chargedExits offset m b ⊆ (spokesAt offset m b).output.toFinset := by
  intro e he
  obtain ⟨a,ha,i,hi,rfl⟩ := charge_mem.mp he
  obtain ⟨hstop,hlater⟩ := nonfinal_block hb ha
  have hslot : (start b a+i)/b = a := by
    rw [show start b a+i = b*a+i by simp [start,Nat.mul_comm],
      Nat.mul_add_div hb,Nat.div_eq_of_lt (by omega : i < b),Nat.add_zero]
  have hlt : start b a+i < last m b a := by
    dsimp [last,start]
    rw [hstop, Nat.succ_mul]
    omega
  have hm : start b a+i < m := by
    have hpos : 0 < (a+1)*b := Nat.mul_pos (by omega) hb
    have hlast : last m b a+1 = (a+1)*b := by dsimp [last]; rw [hstop]; omega
    omega
  apply List.mem_toFinset.mpr
  refine (mem_loop _ _).mpr ⟨start b a+i,hm,?_⟩
  simp only [Program.output_localWork,Program.output_seq,List.mem_append,mem_forward,hslot,Nat.add_assoc]
  exact Or.inl ⟨Nat.add_lt_add_left hlt offset,trivial⟩

private theorem charge_head {offset m b : ℕ} (hb : 0 < b) {e : ℕ × ℕ}
    (he : e ∈ chargedExits offset m b) : e.2+1 < offset+m := by
  obtain ⟨a,ha,_,_,rfl⟩ := charge_mem.mp he
  obtain ⟨hstop,hlater⟩ := nonfinal_block hb ha
  have hpos : 0 < (a+1)*b := Nat.mul_pos (by omega) hb
  dsimp [last]
  rw [hstop]
  omega

def witnesses : ℕ → ℕ → ℕ → Finset (ℕ × ℕ)
  | 0,_,_ => ∅
  | d+1,offset,m => if m ≤ 2 then ∅ else
    let b := Nat.clog 2 m
    chargedExits offset m b ∪ (range (count m b)).biUnion
      (fun a => witnesses d (offset+start b a) (size m b a))

theorem witnesses_spec (d offset m : ℕ) :
    witnesses d offset m ⊆ (path d offset m).output.toFinset ∧
    ∀ e ∈ witnesses d offset m, e.2+1 < offset+m := by
  induction d generalizing offset m with
  | zero => simp [witnesses]
  | succ d ih =>
    rw [witnesses,path]
    split_ifs with hm
    · simp
    · rw [logarithm_spec]
      let b := Nat.clog 2 m
      have hb : 0 < b := Nat.clog_pos (by decide) (by omega)
      have hcase (e : ℕ × ℕ)
          (he : e ∈ chargedExits offset m b ∪ (range (count m b)).biUnion
              (fun a => witnesses d (offset+start b a) (size m b a))) :
          e ∈ (Program.seq (spokesAt offset m b) (Program.seq
            (median (fun i => offset+endpoint m b i) (b+1) 0 (2*count m b))
            (loop (count m b) (fun a => path d (offset+start b a) (size m b a))))).output
          ∧ e.2+1 < offset+m := by
        simp only [Program.output_seq,List.mem_append,mem_loop]
        rcases mem_union.mp he with he | he
        · exact ⟨Or.inl (List.mem_toFinset.mp (charge_to_spokes _ _ _ hb he)),charge_head hb he⟩
        · obtain ⟨a,ha,he⟩ := mem_biUnion.mp he
          have hh := ih (offset+start b a) (size m b a)
          have hs := block_bounds m a hb (mem_range.mp ha)
          have hhead := hh.2 e he
          dsimp [size] at hhead
          exact ⟨Or.inr (Or.inr ⟨a,mem_range.mp ha,List.mem_toFinset.mp (hh.1 he)⟩),by omega⟩
      exact ⟨fun e he => List.mem_toFinset.mpr (hcase e he).1,fun e he => (hcase e he).2⟩

private theorem block_id {m b a x : ℕ} (hb : 0 < b)
    (hstart : start b a ≤ x) (hstop : x < stop m b a) : x/b = a := by
  have hmin : stop m b a ≤ (a+1)*b := min_le_left _ _
  have hlo : a ≤ x/b := (Nat.le_div_iff_mul_le hb).mpr (by simpa only [start] using hstart)
  have hhi : x/b < a+1 := (Nat.div_lt_iff_lt_mul hb).mpr (hstop.trans_le hmin)
  omega

private theorem child_tail {d offset m b a : ℕ} (hb : 0 < b) (ha : a < count m b)
    {e : ℕ × ℕ} (he : e ∈ witnesses d (offset+start b a) (size m b a)) :
    offset+start b a ≤ e.1 ∧ e.1 < offset+stop m b a := by
  have hs := block_bounds m a hb ha
  have h := path_forward d (offset+start b a) (size m b a)
    (List.mem_toFinset.mp ((witnesses_spec d _ _).1 he))
  dsimp [size] at h
  exact ⟨h.1,by omega⟩

private theorem witnesses_succ_card (d offset m : ℕ) (hm : 2 < m) :
    let b := Nat.clog 2 m
    let k := count m b
    (witnesses (d+1) offset m).card =
      (k-1)*(b-1) + ∑ a ∈ range k, (witnesses d (offset+start b a) (size m b a)).card := by
  let b := Nat.clog 2 m
  let k := count m b
  let W := fun a => witnesses d (offset+start b a) (size m b a)
  have hb : 0 < b := Nat.clog_pos (by decide) (by omega)
  change _ = (k-1)*(b-1) + ∑ a ∈ range k, (W a).card
  rw [witnesses,ite_eq_right (by omega : ¬m ≤ 2)]
  change (chargedExits offset m b ∪ (range k).biUnion W).card = _
  have blockOf (a : ℕ) (ha : a < k) (e : ℕ × ℕ) (he : e ∈ W a) : (e.1-offset)/b = a := by
    have h := child_tail hb ha he
    exact block_id hb (by omega : start b a ≤ e.1-offset) (by omega : e.1-offset < stop m b a)
  have hpair : (↑(range k) : Set ℕ).PairwiseDisjoint W := by
    intro a ha c hc hne
    apply disjoint_left.mpr
    intro e hea hec
    exact hne ((blockOf a (mem_range.mp (mem_coe.mp ha)) e hea).symm.trans
      (blockOf c (mem_range.mp (mem_coe.mp hc)) e hec))
  have hdisj : Disjoint (chargedExits offset m b) ((range k).biUnion W) := by
    apply disjoint_left.mpr
    intro e he hex
    obtain ⟨c,hc,hew⟩ := mem_biUnion.mp hex
    have hblock := blockOf c (mem_range.mp hc) e hew
    obtain ⟨a,ha,i,hi,rfl⟩ := charge_mem.mp he
    have hnon := nonfinal_block hb ha
    have hstart : start b a ≤ offset+start b a+i-offset := by omega
    have hstop : offset+start b a+i-offset < stop m b a := by
      rw [hnon.1,Nat.succ_mul]
      dsimp [start]
      omega
    have heq := hblock.symm.trans (block_id hb hstart hstop)
    rw [heq] at hew
    have hhead := (witnesses_spec d (offset+start b a) (size m b a)).2 _ hew
    have hnonempty := block_bounds m a hb (by omega : a < count m b)
    dsimp [last,size] at hhead
    omega
  rw [card_union_of_disjoint hdisj,charge_card _ _ _ hb,card_biUnion hpair]

private theorem clog_two_le {m : ℕ} (hm : 2 < m) : 2 ≤ Nat.clog 2 m := by
  by_contra h
  have hle : Nat.clog 2 m ≤ 1 := by omega
  have hm' := (Nat.clog_le_iff_le_pow (show 1 < (2:ℕ) by decide)).mp hle
  omega

theorem path_work_by_witnesses (d offset m : ℕ) :
    (path d offset m).work ≤ 10+1024*m+4096*(witnesses d offset m).card := by
  induction d generalizing offset m with
  | zero => simpa [witnesses] using path_work 0 offset m
  | succ d ih =>
    rw [path]
    split_ifs with hm
    · rw [witnesses,ite_eq_left hm]
      change (path 0 offset m).work ≤ _
      simpa only [card_empty,Nat.mul_zero,Nat.add_zero,Nat.zero_add,Nat.mul_one] using path_work 0 offset m
    · rw [logarithm_spec,witnesses_succ_card d offset m (by omega)]
      let b := Nat.clog 2 m
      let k := count m b
      have hb : 0 < b := Nat.clog_pos (by decide) (by omega)
      have hb' : 2 ≤ b := clog_two_le (by omega)
      have hbLt : b < m := clog_lt_input (by omega)
      have hk' : 2 ≤ k := (index_iff m 1 hb).mpr (by simpa using hbLt)
      have hk : k ≤ m := count_le_size m hb
      have hkb : k*b ≤ m+b := count_mul_upper m b
      have hmid : 2*k*(b+1) ≤ 6*m := by nlinarith
      have hlocal : m ≤ 4*((k-1)*(b-1)) := calc
        m ≤ k*b := count_mul_lower m hb
        _ ≤ (2*(k-1))*(2*(b-1)) := Nat.mul_le_mul (by omega) (by omega)
        _ = _ := by ring
      have hnet := median_work (fun i => offset+endpoint m b i) (b+1) 0 (2*k)
      have hs := spokesAt_work offset m b
      let children := fun a => path d (offset+start b a) (size m b a)
      let w := ∑ a ∈ range k,(witnesses d (offset+start b a) (size m b a)).card
      have hchildren : (loop k children).work ≤ 1+20*k+1024*m+4096*w := by
        rw [loop_work]
        have hsum := Finset.sum_le_sum
          (s := range k) (fun a _ => ih (offset+start b a) (size m b a))
        simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_range,nsmul_eq_mul,
          ← Finset.mul_sum,k,sizes_sum m hb] at hsum
        change (∑ a ∈ range k, (children a).work) ≤ k*10+1024*m+4096*w at hsum
        omega
      change 32+8*(b+1) + ((spokesAt offset m b).work+
        ((median _ (b+1) 0 (2*k)).work+(loop k children).work+1)+1)+1 ≤
          10+1024*m +4096*((k-1)*(b-1)+w)
      nlinarith

theorem generate_consecutive (m i : ℕ) (hi : i+1 < m) :
    (i,i+1) ∈ (generate m).output.toFinset := by
  let E := (generate m).output.toFinset
  obtain ⟨a,b,c,h₁,h₂,h₃,h₄⟩ := generate_route m (i:=i) (j:=i+1) (by omega) hi
  have increasing {x y : ℕ} (h : Leg E x y) : x ≤ y := by
    rcases h with rfl | he
    · exact le_rfl
    · exact (generate_forward m (List.mem_toFinset.mp he)).1.le
  have hia := increasing h₁
  have hab := increasing h₂
  have hbc := increasing h₃
  have hc := increasing h₄
  by_contra hmiss
  have same {x y : ℕ} (hx : i ≤ x) (hy : y ≤ i+1) (h : Leg E x y) : x = y := by
    rcases h with h | he
    · exact h
    · have hlt := (generate_forward m (List.mem_toFinset.mp he)).1
      have hx' : x=i := by omega
      have hy' : y=i+1 := by omega
      exact (hmiss (by simpa only [hx',hy'] using he)).elim
  have he₁ := same le_rfl (by omega) h₁
  have he₂ := same hia (by omega) h₂
  have he₃ := same (by omega) hc h₃
  have he₄ := same (by omega) le_rfl h₄
  omega

theorem generate_card_lower (m : ℕ) : m-1 ≤ (generate m).output.toFinset.card := by
  let E := (range (m-1)).image (fun i => (i,i+1))
  have hsub : E ⊆ (generate m).output.toFinset := by
    intro e he
    obtain ⟨i,hi,rfl⟩ := mem_image.mp he
    have hi' := mem_range.mp hi
    exact generate_consecutive m i (by omega)
  have hc : E.card = m-1 := by
    have hinj : Function.Injective (fun i : ℕ => (i,i+1)) := fun _ _ h => congrArg Prod.fst h
    simp only [E,Finset.card_image_of_injective _ hinj,card_range]
  exact hc ▸ Finset.card_le_card hsub

theorem generate_work_output_linear (m : ℕ) :
    (generate m).work ≤ 1200+5200*(generate m).output.toFinset.card := by
  unfold generate
  split_ifs with hm
  · simp [Program.work]
  · have hheight := (heightWithWork_spec m).2
    have hp := path_work_by_witnesses (heightWithWork m).1 0 m
    have hsub := Finset.card_le_card (witnesses_spec (heightWithWork m).1 0 m).1
    have hlen := generate_card_lower m
    unfold generate at hlen
    rw [ite_eq_right hm,Program.output_localWork] at hlen
    simp only [Program.output_localWork]
    change 8+(heightWithWork m).2+(path (heightWithWork m).1 0 m).work+1 ≤ _
    omega

end GreedyShortcuts.PathOutput
