import OnlineReachabilityPreservers.ZoneIrisDirect

/-! At most two comparisons remain outside a long repetition. The first and last cannot coincide because both would share the endpoints of the direct comparison. -/

set_option autoImplicit false
namespace OnlineReachabilityPreservers.EightRanks
open Finset Detour
open SevenRanks (Base Test Last score score_ge Saved apart)
local notation "Before" => SourceAudit.BeforeIn
variable {n p : ℕ} {rows kept : Fin p → List (Fin n)}
  {P A B C D E R S : Fin p} {x y z u v w t : Fin n}

namespace Trace
variable (c : Trace rows kept)

theorem ends {j : ℕ} (e : j+1 = c.l) : c.r 0 ≠ c.r j := by
  intro same
  have final := c.old j (by omega)
  rw [e,← same] at final
  exact c.notOn c.first.symm c.river (c.old 0 (by omega)).1 final.2.1

theorem shortPart {s t : ℕ} (start : s ≤ t) (stop : t ≤ c.l) (size : t ≤ s+2) :
    ∃ a, Guarded rows (Last c.R (c.v c.l)) (c.v s) (c.v t) a ∧
      a.Nodup ∧ a.length = t-s ∧ c.Used s t a ∧ c.R ∉ a := by
  have nd : ∀ ⦃i j⦄, s ≤ i → i < j → j < t → c.r i ≠ c.r j := by
    intro i j lo lt hi
    rw [show j = i+1 by omega]
    exact c.adj i (by omega)
  obtain ⟨a,g,_,one,len,u⟩ := c.segment start stop nd (fun _ _ h => c.terminal (h.trans_le stop))
  exact ⟨a,g,one,len,u,c.avoid u (fun _ _ h => c.outside _ (h.trans_le stop))⟩

theorem near {i j : ℕ} (lt : i < j) (hi : j < c.l) (small : j ≤ i+2) :
    c.r i ≠ c.r j := by
  rcases (show j = i+1 ∨ j = i+2 by omega) with rfl|rfl
  · exact c.adj i hi
  exact c.skip i hi

theorem exterior {i j : ℕ} (wide : i+4 ≤ j) (hi : j < c.l) (same : c.r i = c.r j)
    (drop : Before rows (c.r i) (c.v (j+1)) (c.v i)) :
    (rows (c.r i)).idxOf (c.v (j+1)) ≤ score rows (Arc rows) (c.r i) (c.v i) := by
  have lim := c.short
  obtain ⟨a,f,one,len,u,no⟩ := c.shortPart (Nat.zero_le i) (by omega) (by omega)
  obtain ⟨b,g,two,size,v,miss⟩ := c.shortPart hi le_rfl (by omega)
  have offa : c.r i ∉ a :=
    c.avoid u (fun _ _ h => c.near h (by omega) (by omega))
  have offb : c.r i ∉ b := by
    rw [same]
    exact c.avoid v (fun _ l h => (c.near l h (by omega)).symm)
  have nd : (a ++ b).Nodup := by
    refine List.nodup_append.mpr ⟨one,two,?_⟩
    rintro A m B n rfl
    obtain ⟨x,lo,hx,rfl⟩ := u _ m
    obtain ⟨y,low,hy,e⟩ := v _ n
    rw [show x = 0 by omega] at e
    exact c.ends (by omega : y+1 = c.l) e.symm
  have diff : c.v c.l ≠ c.v i := fun e => by
    have := c.inj le_rfl (show i ≤ c.l by omega) e
    omega
  have earlier : Last c.R (c.v c.l) (c.r i) (c.v (j+1)) := by
    rw [same]
    exact c.terminal hi
  refine score_ge (l := c.R :: (a ++ b)) drop.1
    ⟨drop,c.v c.l,diff,c.R,c.v 0,a,b,rfl,c.river,f,earlier,g,?_,?_,?_⟩
  · exact List.nodup_cons.mpr ⟨by simp [no,miss],nd⟩
  · simp [c.outside i (by omega),offa,offb]
  rw [List.length_cons,List.length_append]; omega

end Trace

end OnlineReachabilityPreservers.EightRanks
