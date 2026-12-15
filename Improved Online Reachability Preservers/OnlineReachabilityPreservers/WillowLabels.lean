import OnlineReachabilityPreservers.WillowLayers

/-! Use three coordinates to forbid return blocks, vertex names and external paths at once. -/

set_option autoImplicit false
namespace OnlineReachabilityPreservers.Willow
open Finset Comparison HalfCrossing Crest
open scoped Classical
local notation "Before" => SourceAudit.BeforeIn
variable {n p W : ℕ} {src rows : Family n p} {i : Fin p} {x y z : Fin n}

abbrev Label (n p : ℕ) := Fin (n+1) ⊕ Fin n ⊕ Fin p

def code (src : Family n p) (W : ℕ) (v : Cell n p) : Fin (n+1) :=
  ⟨min (block src W v.1 v.2) n,Nat.lt_succ_of_le (min_le_right ..)⟩

def keys (src : Family n p) (W : ℕ) (j : Fin 3) (v : Cell n p) : Label n p :=
  if j = 0 then .inl (code src W v) else if j = 1 then .inr (.inl v.2) else .inr (.inr v.1)

def masks (A : Finset ℕ) (B : Finset (Fin n)) (C : Finset (Fin p))
    (j : Fin 3) : Finset (Label n p) :=
  if j = 0 then A.image fun a => .inl ⟨min a n,Nat.lt_succ_of_le (min_le_right ..)⟩
  else if j = 1 then B.image fun b => .inr (.inl b) else C.image fun c => .inr (.inr c)

def omitRows (S : Finset (Cell n p)) (i : Fin p) (C : Finset (Fin p)) :=
  S.filter fun u => u.1 = i ∨ u.1 ∉ C

variable {S : Finset (Cell n p)} {h t : ℕ} {v : Cell n p}

theorem code_value (nd : ∀ i, (src i).Nodup) (W : ℕ) (v : Cell n p) :
    (code src W v).val = block src W v.1 v.2 := by
  have len : (src v.1).length ≤ n := by
    rw [← List.toFinset_card_of_nodup (nd _)]
    simpa using card_le_univ (src v.1).toFinset
  exact min_eq_left ((Nat.div_le_self ..).trans (List.idxOf_le_length.trans len))

theorem ordered_spread (s : Sound src) (e : Spread src (view src S) W v t) :
    ∃ a x y d, Start (view src S) v.1 v.2 a true ∧ Link (view src S) v.1 v.2 x true ∧
      Start (view src S) v.1 v.2 y false ∧ Link (view src S) v.1 v.2 d false ∧
      block src W v.1 a ≤ block src W v.1 x ∧ block src W v.1 x < t ∧
      t ≤ block src W v.1 y ∧ block src W v.1 y ≤ block src W v.1 d := by
  obtain ⟨⟨a,b⟩,⟨d,f⟩,⟨x,l,lo⟩,y,r,hi⟩ := e
  have g := s.restrict (view_sub src S)
  exact ⟨a,x,y,d,b,l,r,f,lift_le (s.1 _) (view_sub src S _) b.on l.1 (ordered g b l),lo,hi,
    lift_le (s.1 _) (view_sub src S _) r.on f.1 (ordered g r f)⟩

theorem dispersed (s : Sound src) (st : Stable src W h (keys src W) S v) :
    ∃ t, ∀ A : Finset ℕ, A.card ≤ h → ∀ B : Finset (Fin n), B.card ≤ h →
      ∀ C : Finset (Fin p), C.card ≤ h →
      let F := view src (omitRows S v.1 C)
      ∃ a x y d, Start F v.1 v.2 a true ∧ Link F v.1 v.2 x true ∧
        Start F v.1 v.2 y false ∧ Link F v.1 v.2 d false ∧
        block src W v.1 a ≤ block src W v.1 x ∧ block src W v.1 x < t ∧
        t ≤ block src W v.1 y ∧ block src W v.1 y ≤ block src W v.1 d ∧
        block src W v.1 x ∉ A ∧ y ∉ B := by
  obtain ⟨q,r⟩ := st
  refine ⟨q,?_⟩
  intro A ha B hb C hc F
  let E := allow (keys src W) S v (masks A B C)
  have size (l) : (masks A B C l).card ≤ h := by
    unfold masks
    split_ifs <;> exact card_image_le.trans (by assumption)
  obtain ⟨a,x,y,d,b,l,f,g,ax,xq,qy,yd⟩ := ordered_spread s (r _ size)
  have sub : E ⊆ omitRows S v.1 C := by
    intro u hit
    obtain ⟨m,good⟩ := allowed.mp hit
    refine mem_filter.mpr ⟨m,?_⟩
    rcases good 2 with same|off
    · exact .inl (by simpa [keys] using same)
    exact .inr fun bad => off (by simpa [keys,masks] using bad)
  refine ⟨a,x,y,d,b.mono s.1 sub,l.mono s.1 sub,f.mono s.1 sub,g.mono s.1 sub,ax,xq,qy,yd,?_,?_⟩
  · have hit : (v.1,x) ∈ E := fiber_mem.mp (of_decide_eq_true (List.mem_filter.mp l.1).2)
    rcases (allowed.mp hit).2 0 with same|off
    · have eq : code src W (v.1,x) = code src W v := by simpa [keys] using same
      have hy : Before (view src E) v.1 y v.2 := f.1
      have le : block src W v.1 y ≤ block src W v.1 v.2 :=
        Nat.div_le_div_right (listBefore_of_sublist (s.1 _) (view_sub src E _) hy).2.2.le
      have bad := congrArg Fin.val eq
      rw [code_value s.1,code_value s.1] at bad
      exact ((xq.trans_le (qy.trans le)).ne bad).elim
    intro bad
    apply off
    simp only [masks,keys,↓reduceIte]
    exact mem_image.mpr ⟨_,bad,rfl⟩
  have hit : (v.1,y) ∈ E := fiber_mem.mp (of_decide_eq_true (List.mem_filter.mp f.on).2)
  rcases (allowed.mp hit).2 1 with same|off
  · exact (listBefore_ne (show Before (view src E) v.1 y v.2 from f.1)
      (by simpa [keys] using same)).elim
  exact fun bad => off (by simpa [keys,masks] using bad)

end OnlineReachabilityPreservers.Willow
