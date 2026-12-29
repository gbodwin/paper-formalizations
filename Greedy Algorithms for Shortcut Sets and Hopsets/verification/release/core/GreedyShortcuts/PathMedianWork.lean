import GreedyShortcuts.PathOutputWork

/-! Median endpoint routes produced by interval loops. No sort, scan of all
endpoint pairs, or deduplication is required. Equal projected endpoints
represent a zero-length leg, so only strictly forward pairs are emitted. -/
namespace GreedyShortcuts.PathOutput

private def mappedForward (index : ℕ → ℕ) (i j : ℕ) : Program :=
  .localWork 32 (forward (index i) (index j))

@[simp] private theorem mappedForward_mem (index : ℕ → ℕ) (i j : ℕ) (e : ℕ × ℕ) :
    e ∈ (mappedForward index i j).output ↔ index i < index j ∧ e = (index i,index j) := by
  simp [mappedForward]

private theorem mappedForward_work (index : ℕ → ℕ) (i j : ℕ) :
    (mappedForward index i j).work = 47 := by
  simp [mappedForward,Program.work,forward_work]

/-- The cost charges for looking up an endpoint by bounded word arithmetic.
The correctness result below also applies to any other mapping. -/
def median (index : ℕ → ℕ) : ℕ → ℕ → ℕ → Program
  | 0,_,_ => .done
  | d+1,offset,m => if m ≤ 1 then .done else
    let mid := m/2
    let right := mid+1
    .localWork 32 (.seq
      (.seq (loop mid (fun i => mappedForward index (offset+i) (offset+mid)))
        (loop (m-right) (fun i => mappedForward index (offset+mid) (offset+(right+i)))))
      (.seq (median index d offset mid) (median index d (offset+right) (m-right))))

theorem median_work (index : ℕ → ℕ) (d offset m : ℕ) :
    (median index d offset m).work ≤ 1 + 96*m*d := by
  induction d generalizing offset m with
  | zero => simp [median,Program.work]
  | succ d ih =>
    rw [median]
    split_ifs with hm
    · simp [Program.work]
    · let a := m/2
      let b := m-(a+1)
      have hs : a+b+1=m := by dsimp [a,b]; omega
      have hleft := loop_work_le a 47 (fun i => mappedForward index (offset+i) (offset+a))
        (fun i _ => (mappedForward_work _ _ _).le)
      have hright := loop_work_le b 47 (fun i => mappedForward index (offset+a) (offset+(a+1+i)))
        (fun i _ => (mappedForward_work _ _ _).le)
      have hic := ih offset a
      have hic' := ih (offset+(a+1)) b
      simp only [Program.work]
      change 32 + ((loop a (fun i => mappedForward index (offset+i) (offset+a))).work+
        (loop b (fun i => mappedForward index (offset+a) (offset+(a+1+i)))).work+1+
        ((median _ d offset a).work+(median _ d (offset+(a+1)) b).work+1)+1)+1 ≤ _
      calc
        _ ≤ 40 + 57*(a+b) + 96*(a+b)*d := by linarith
        _ ≤ 1 + 96*m*(d+1) := by nlinarith

theorem mem_median {index : ℕ → ℕ} {e : ℕ × ℕ} (d offset m : ℕ) :
    e ∈ (median index d offset m).output ↔
      ∃ q ∈ PathMedian.edges d m, e = (index (offset+q.1),index (offset+q.2)) ∧ e.1 < e.2 := by
  induction d generalizing offset m with
  | zero => simp [median,PathMedian.edges]
  | succ d ih =>
    rw [median]
    split_ifs with hm
    · simp only [Program.output_done,List.not_mem_nil,false_iff]
      rintro ⟨q,hq,_,_⟩
      have h := PathMedian.edges_forward _ _ hq
      omega
    · simp only [Program.output_localWork,Program.output_seq,List.mem_append,mem_loop,mappedForward_mem,ih]
      constructor
      · rintro ((⟨i,hi,hlt,rfl⟩ | ⟨i,hi,hlt,rfl⟩) | (⟨q,hq,rfl,hlt⟩ | ⟨q,hq,rfl,hlt⟩))
        · exact ⟨(i,m/2),Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i,Finset.mem_range.mpr hi,rfl⟩))),rfl,hlt⟩
        · exact ⟨(m/2,m/2+1+i),Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i,Finset.mem_range.mpr hi,rfl⟩))),rfl,hlt⟩
        · exact ⟨q,Finset.mem_union_left _ (Finset.mem_union_right _ hq),rfl,hlt⟩
        · refine ⟨(m/2+1+q.1,m/2+1+q.2),Finset.mem_union_right _
            (Finset.mem_image.mpr ⟨q,hq,rfl⟩),?_,hlt⟩
          simp only [Nat.add_assoc]
      · rintro ⟨q,hq,rfl,hlt⟩
        rcases Finset.mem_union.mp hq with h | h
        · rcases Finset.mem_union.mp h with hp | hchild
          · rcases Finset.mem_union.mp hp with hl | hr
            · obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hl
              exact Or.inl (Or.inl ⟨i,Finset.mem_range.mp hi,hlt,rfl⟩)
            · obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hr
              exact Or.inl (Or.inr ⟨i,Finset.mem_range.mp hi,hlt,rfl⟩)
          · exact Or.inr (Or.inl ⟨q,hchild,rfl,hlt⟩)
        · obtain ⟨w,hw,he⟩ := Finset.mem_image.mp h
          subst q
          exact Or.inr (Or.inr ⟨w,hw,by simp only [Nat.add_assoc],
            by simpa only [Nat.add_assoc] using hlt⟩)

theorem median_two_legs {index : ℕ → ℕ} {m d i j : ℕ} (hm : m ≤ 2^d) (hij : i ≤ j)
    (hj : j < m) (hindex : ∀ x y, x ≤ y → y < m → index x ≤ index y) :
    ∃ z, PathFour.Leg (median index d 0 m).output.toFinset (index i) z ∧
      PathFour.Leg (median index d 0 m).output.toFinset z (index j) := by
  classical
  obtain ⟨z,hiz,hzj,hl,hr⟩ := PathMedian.two_legs d m i j hm hij hj
  have lift (x y : ℕ) (hxy : x ≤ y) (hy : y < m)
      (he : x = y ∨ (x,y) ∈ PathMedian.edges d m) :
      PathFour.Leg (median index d 0 m).output.toFinset (index x) (index y) := by
    rcases (hindex x y hxy hy).lt_or_eq with hlt | hequal
    · rcases he with rfl | he
      · exact (lt_irrefl _ hlt).elim
      · right
        apply List.mem_toFinset.mpr
        exact (mem_median _ _ _).mpr ⟨(x,y),he,by simp,hlt⟩
    · exact Or.inl hequal
  exact ⟨index z,lift i z hiz (hzj.trans_lt hj) hl,lift z j hzj hj hr⟩

end GreedyShortcuts.PathOutput
