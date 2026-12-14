import OnlineReachabilityPreservers.FallingBands

/-! Along a curve of constant product, the endpoint cubic bound
does not increase with the number of steps. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Falling
open Finset
open scoped Classical
variable {k a i l : ℕ}

def paths (a i : ℕ) := 2^(2*a-i)
def Across (k a i : ℕ) :=
  Band k (2^(a+6+i)) (4*paths a i) (145*paths a i)

noncomputable def area (k a l : ℕ) :=
  (Ioc 0 l).filter (Across k a)

theorem halves (step : i < 2*a) : paths a i = 2*paths a (i+1) := by
  unfold paths
  rw [show 2*a-i=2*a-(i+1)+1 by omega,pow_succ']

theorem product (le : i ≤ 2*a) : 2^(a+6+i)*paths a i = 2^(3*a+6) := by
  unfold paths
  rw [← pow_add,show a+6+i+(2*a-i)=3*a+6 by omega]

theorem of_win (small : l ≤ 2*a) : wins k (a+6) (paths a) l ⊆ area k a l := by
  intro i m
  obtain ⟨inside,good⟩ := mem_filter.mp m
  obtain ⟨pos,le⟩ := mem_Ioc.mp inside
  have twice := halves (a:=a) (i:=i-1) (by omega)
  rw [show i-1+1=i by omega] at twice
  refine mem_filter.mpr ⟨inside,fun p hp cap => ?_⟩
  have q : paths a i ≤ 2^(2*a+1) := Nat.pow_le_pow_right (by decide) (by omega)
  exact good p (by omega) cap (room q cap pos)

theorem falling (lo : 6 ≤ k) (hi : k ≤ 8) (stop : l+2 ≤ a) :
    47*l ≤ 448+95*(area k a l).card := by
  have h := count (a:=a+6) (l:=l) (Q:=paths a) (R:=1) (b:=2*a-l) (c:=2*a) lo hi
    (by simp [paths]) (fun _ _ => by unfold paths; positivity)
    (fun j lt => (halves (a:=a) (i:=j) (by omega)).le)
    le_rfl (by omega) (by omega)
  have := card_le_card (of_win (k:=k) (l:=l) (a:=a) (by omega))
  omega

end OnlineReachabilityPreservers.Falling
