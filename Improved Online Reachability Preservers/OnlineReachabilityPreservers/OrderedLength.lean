import OnlineReachabilityPreservers.OrderedDichotomy

/-! For the row lengths alone the extra input cutoff is linear.
Keeping a stronger cycle exclusion permits a subsequent degree split. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.OrderedExpansion
open Finset Detour
local notation "Before" => SourceAudit.BeforeIn
variable {n p h k W : ℕ} {rows mid kept : Fin p → List (Fin n)}
  {i j a b c d : Fin p} {x y z t u v : Fin n}
open Comparison RowBand
variable {g : ℕ}

def cost (g h : ℕ) := ((4*g)^2)^g * ((4*h)^2 * (4*h)^2)
def fullLoss (g h : ℕ) := 2*cost g h*(1152*523)
def rowLoss (g h : ℕ) := 8*(2*cost g h)^2

theorem prepare (ss : ∀ i, (rows i).Nodup)
    (free : HalfBridgeFree (Before rows) k) (large : 2 ≤ g)
    (prune : g*(g+1)+1 ≤ k) (budget : 2*h+6 ≤ k) (pos : 0 < h)
    (hn : 0 < n) (hp : 0 < p) (long : p ≤ mass rows) :
    Cascade.Output n p (h+4) (mass rows) (fullLoss g h) ∨
      Uniform n p (h+4) g (mass rows) (rowLoss g h) := by
  obtain ⟨core,sub,share,safe⟩ := eliminate_half_cycles rows ss (by omega : 0 < g)
    (fun _ le => free (le.trans prune))
  have nd (i) := (sub i).nodup (ss i)
  have ok : HalfBridgeFree (Before core) k :=
    localOrderAdmissible_of_sublist (half := true) ss sub free
  obtain ⟨a,part,left,first⟩ := reserve_one core nd pos
  obtain ⟨b,inside,right,second⟩ := reserve_one a (fun i => (part i).nodup (nd i)) pos
  have within (i) := (inside i).trans (part i)
  have valid : HalfBridgeFree (Before b) k :=
    localOrderAdmissible_of_sublist (half := true) nd within ok
  have stay : NoCycle b g := by
    intro i x y u step path nu off size
    exact safe (listBefore_of_sublist (nd i) (within i) step) (path.lift nd within) nu off size
  have base : Base core b k :=
    ⟨fun i _ _ e => listBefore_of_sublist (nd i) (within i) e,
      TerminalCut.unique_of_noCycle stay (by omega) valid (by omega),
      fun _ _ _ _ e r d off len => stay e r d off (by omega),ok⟩
  have keep : mass rows ≤ cost g h * mass b := by
    rw [cost,mul_assoc,mul_assoc]
    exact share.trans (Nat.mul_le_mul_left _ (left.trans (Nat.mul_le_mul_left _ right)))
  exact alternative nd part inside first second base stay budget hn hp long
    (sum_le_sum fun i _ => ((within i).trans (sub i)).length_le) keep

def lengthLoss (h : ℕ) := max (4*fullLoss 2 h) (rowLoss 2 h)

/-- With input cutoff 2h+6, achieve equal positive lengths under
half exclusion through h+4. There is no degree condition here. -/
theorem flat (ss : ∀ i, (rows i).Nodup) (free : HalfBridgeFree (Before rows) (2*h+6))
    (pos : 0 < h) (hn : 0 < n) (hp : 0 < p) (positive : 0 < mass rows) :
    Flat n p (h+4) (mass rows) (lengthLoss h) := by
  by_cases long : p ≤ mass rows
  · rcases prepare ss free (by decide : 2 ≤ 2) (by omega) le_rfl pos hn hp long with full|even
    · exact (of_full full positive).weaken (le_max_left ..)
    obtain ⟨q,fit,out,nd,ok,_,lower,_,equal⟩ := even
    have live : 0 < mass out := Nat.pos_of_mul_pos_left (positive.trans_le lower)
    have ne : (univ : Finset (Fin q)).Nonempty := by
      by_contra! empty
      simp [mass,empty] at live
    obtain ⟨i,_⟩ := ne
    have pq := Nat.zero_lt_of_lt i.isLt
    have high : 0 < q*(out i).length := by rwa [equal]
    refine ⟨n,le_rfl,q,fit,(out i).length,pq,Nat.pos_of_mul_pos_left high,?_,out,nd,ok,?_⟩
    · rw [equal]
      exact lower.trans (Nat.mul_le_mul_right _ (le_max_right ..))
    intro j
    exact Nat.eq_of_mul_eq_mul_left pq ((equal j).trans (equal i).symm)
  have small : mass rows ≤ 1*max n p := by omega
  exact (of_full (Cascade.linear hn hp positive (by decide) small) positive).weaken
    (le_trans (by apply Nat.mul_le_mul_left; unfold fullLoss cost; exact Nat.succ_le_of_lt (by positivity)
      : 4*1 ≤ 4*fullLoss 2 h) (le_max_left ..))

end OnlineReachabilityPreservers.OrderedExpansion
