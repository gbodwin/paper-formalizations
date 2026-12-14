import OnlineReachabilityPreservers.InclineFibers

/-! Within a common return block record strict drops in arc blocks.
Within a common arc block record strict rises in return blocks. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Incline
open Finset
variable {n p : ℕ} (u : Fin p → List (Fin n)) (i : Fin p) (L : ℕ)

abbrev Key := Fin ((u i).length/L+1)

def loc (x : Fin n) : Key u i L :=
  ⟨(u i).idxOf x/L,Nat.lt_succ_of_le (Nat.div_le_div_right List.idxOf_le_length)⟩

noncomputable def a (x : Fin n) : Key u i L :=
  ⟨arcRank u i x/L,Nat.lt_succ_of_le (Nat.div_le_div_right
    (by unfold arcRank rowStartRank; exact Finset.sup_le fun _ _ => List.idxOf_le_length))⟩

noncomputable def b (x : Fin n) : Key u i L :=
  ⟨riverRank u i x/L,Nat.lt_succ_of_le (Nat.div_le_div_right
    (by unfold riverRank rowStartRank; exact Finset.sup_le fun _ _ => List.idxOf_le_length))⟩

def fall (z w : Fin n) : Prop :=
  (u i).idxOf z < (u i).idxOf w ∧ b u i L z = b u i L w ∧ a u i L w < a u i L z

def rise (z w : Fin n) : Prop :=
  (u i).idxOf z < (u i).idxOf w ∧ a u i L z = a u i L w ∧ b u i L z < b u i L w

theorem orders : Strict (fall u i L) ∧ Strict (rise u i L) := by
  constructor
  · exact ⟨fun _ e => e.1.false, fun _ _ _ f g =>
      ⟨f.1.trans g.1,f.2.1.trans g.2.1,g.2.2.trans f.2.2⟩⟩
  exact ⟨fun _ e => e.1.false, fun _ _ _ f g =>
    ⟨f.1.trans g.1,f.2.1.trans g.2.1,f.2.2.trans g.2.2⟩⟩

noncomputable def mixed := (u i).toFinset \ compatibleRowEndpoints u i L

def Safe (T : Finset (Fin n)) (key : Fin n → Key u i L) : Prop :=
  ∀ z ∈ T, ∀ w ∈ T, (u i).idxOf z < (u i).idxOf w → key z = key w →
    ∀ x ∈ T, (a u i L w ≤ loc u i L x ∧ loc u i L x ≤ a u i L z ∨
      b u i L z ≤ loc u i L x ∧ loc u i L x ≤ b u i L w) → loc u i L x = key z

variable {u i L} {S : Finset (Fin n)}

theorem away (free : HalfBridgeFree (SourceAudit.BeforeIn u) 6)
    (unique : ∀ ⦃i j x y⦄, i ≠ j → x ∈ u i → x ∈ u j → y ∈ u i → y ∈ u j → x = y)
    (safe : ∀ P z B, ¬ SharedDeparture u P z B) (x) (m : x ∈ mixed u i L) :
    loc u i L x ≠ a u i L x := by
  obtain ⟨on,off⟩ := mem_sdiff.mp m
  have pos : 0 < riverRank u i x :=
    Nat.pos_of_ne_zero fun e => off (mem_filter.mpr ⟨on,.inr (.inl e)⟩)
  have ab : a u i L x ≤ b u i L x :=
    Nat.div_le_div_right (rowArcRank_le_earlyRank free unique safe pos)
  have bp : b u i L x ≤ loc u i L x :=
    Nat.div_le_div_right (rowStartRank_le _ (List.mem_toFinset.mp on)
      (fun _ h e => h.1.2.2.asymm e.2.2))
  intro eq
  exact off (mem_filter.mpr ⟨on,.inr (.inr (congrArg Fin.val (le_antisymm ab (bp.trans_eq eq))))⟩)

theorem byReturn (sub : S ⊆ mixed u i L)
    (skip : ∀ x ∈ mixed u i L, loc u i L x ≠ a u i L x)
    (good : Independent (fall u i L) S) :
    ∃ T ⊆ S, S.card ≤ 5*T.card ∧ Safe u i L T (b u i L) := by
  obtain ⟨T,small,pay,alt⟩ := exists_fifth_equal_or_cut S (loc u i L) (a u i L)
  refine ⟨T,small,pay,?_⟩
  intro z mz w mw before eq x mx h
  rcases h with ⟨left,right⟩|⟨left,right⟩
  · have le : a u i L z ≤ a u i L w :=
      le_of_not_gt fun lt => good z (small mz) w (small mw) ⟨before,eq,lt⟩
    rcases alt with near|far
    · exact (skip z (sub (small mz)) (near z mz)).elim
    exact (far x mx z mz (le_antisymm right (le.trans left))).elim
  exact le_antisymm (right.trans_eq eq.symm) left

end OnlineReachabilityPreservers.Incline
