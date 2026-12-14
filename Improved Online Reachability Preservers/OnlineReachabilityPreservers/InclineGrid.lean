import OnlineReachabilityPreservers.InclineCleaning

/-! A nonempty simultaneous core uses at least h squared distinct block
pairs. The sets of second coordinates need not coincide. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Incline
open Finset
local notation "Before" => SourceAudit.BeforeIn
variable {n p L h : ℕ} {u rows : Fin p → List (Fin n)} {i : Fin p} {S : Finset (Fin n)}

noncomputable def cells (u : Fin p → List (Fin n)) (i : Fin p) (L : ℕ)
    (S : Finset (Fin n)) := S.image fun x => (a u i L x,b u i L x)

theorem columns (core : Core (fall u i L) (rise u i L) h S) {j}
    (hit : j ∈ S.image (a u i L)) :
    h ≤ ((cells u i L S).filter fun e => e.1 = j).card := by
  obtain ⟨x,m,rfl⟩ := mem_image.mp hit
  obtain ⟨C,sub,on,big,line⟩ := (core x m).2
  refine big.trans (card_le_card_of_injOn (fun y => (a u i L y,b u i L y)) ?_ ?_)
  · intro y my
    refine mem_filter.mpr ⟨mem_image_of_mem _ (sub my),?_⟩
    by_cases eq : y = x
    · exact congrArg (a u i L) eq
    exact (line y my x on eq).elim (fun t => t.2.1) (fun t => t.2.1.symm)
  intro y my z mz eq
  by_contra ne
  have same : b u i L y = b u i L z := congrArg Prod.snd eq
  exact (line y my z mz ne).elim (fun t => t.2.2.ne same) (fun t => t.2.2.ne same.symm)

theorem square (core : Core (fall u i L) (rise u i L) h S) (some : S.Nonempty) :
    h^2 ≤ (cells u i L S).card := by
  obtain ⟨x,m⟩ := some
  obtain ⟨C,sub,_,big,line⟩ := (core x m).1
  have many : h ≤ (S.image (a u i L)).card := by
    refine big.trans (card_le_card_of_injOn (a u i L) (fun y my => mem_image_of_mem _ (sub my)) ?_)
    intro y my z mz eq
    by_contra ne
    exact (line y my z mz ne).elim (fun t => t.2.2.ne eq.symm) (fun t => t.2.2.ne eq)
  have first : Set.MapsTo Prod.fst (cells u i L S : Set (Key u i L × Key u i L)) (S.image (a u i L) : Set (Key u i L)) := by
    intro z mz
    obtain ⟨y,my,rfl⟩ := mem_image.mp mz
    exact mem_image_of_mem _ my
  rw [pow_two,card_eq_sum_card_fiberwise first]
  refine (Nat.mul_le_mul_right h many).trans ?_
  rw [← smul_eq_mul,← sum_const]
  exact sum_le_sum fun _ mj => columns core mj

theorem sparse (nd : ∀ i, (rows i).Nodup) (free : HalfBridgeFree (Before rows) 6)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ mass rows) (long : p ≤ mass rows) (ph : 0 < h)
    (rep : Repair rows u)
    (few : let L := mass rows/p
           40*(∑ i, if h^2 ≤ (cells u i L (mixed u i L)).card then (mixed u i L).card else 0)
             ≤ mass rows) :
    Result n p (mass rows) (loss h) := by
  apply indexed nd free hn hp dense long ph rep
  rintro ⟨U,sub,core,many⟩
  refine many.not_ge (le_trans (Nat.mul_le_mul_left _ (sum_le_sum ?_)) few)
  intro i _
  split
  · exact card_le_card (sub i)
  rename_i low
  rcases (U i).eq_empty_or_nonempty with zero|some
  · simp [zero]
  exact (low ((square (core i) some).trans (card_le_card (image_mono _ (sub i))))).elim

end OnlineReachabilityPreservers.Incline
