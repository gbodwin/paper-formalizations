import OnlineReachabilityPreservers.NineFanSplice

/-! Pick the four witnesses at an occurrence with no common external labels.
The separation threshold stays fixed across all choices. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.NineFan
open Finset Detour TerminalCut TerminalNine Comparison
local notation "Before" => SourceAudit.BeforeIn
variable {n p h t : ℕ} {rows part : Family n p} {i R S : Fin p} {v x u y : Fin n}
  {a b : List (Fin p)}

structure Panel (p : ℕ) where
  short : Fin p
  pre : List (Fin p)
  river : Fin p
  front : List (Fin p)
  four : List (Fin p)
  six : List (Fin p)

def Panel.external (g : Panel p) :=
  ((g.river :: g.front) ++ g.six) ++ g.four ++ (g.short :: g.pre)

structure Good (rows : Family n p) (i : Fin p) (v : Fin n) (P : Fin p) (g : Panel p) : Prop where
  small : Entrance rows 1 v i g.short g.pre
  entry : Entrance rows 3 v i g.river g.front
  high : P ≤ g.river
  early : Loop rows i v i 4 g.four
  closing : Loop rows i v P 6 g.six
  clean : (i::g.external).Nodup

variable {P : Fin p} {g : Panel p} {B : Finset (Fin p)}

theorem Good.size (good : Good rows i v P g) : g.external.length ≤ 14 := by
  obtain ⟨_,_,_,_,four⟩ := good.early
  obtain ⟨_,_,_,_,six⟩ := good.closing
  have := good.small.1
  have := good.entry.1
  simp only [Panel.external,List.length_append,List.length_cons]
  omega

theorem combine (left : (i::a).Nodup) (right : (i::b).Nodup)
    (miss : Avoid B a) (fresh : Avoid (B ∪ a.toFinset) b) :
    (i::(a ++ b)).Nodup ∧ Avoid B (a ++ b) := by
  obtain ⟨off,h₁⟩ := List.nodup_cons.mp left
  obtain ⟨clear,h₂⟩ := List.nodup_cons.mp right
  refine ⟨List.nodup_cons.mpr ⟨by simp [off,clear],List.nodup_append.mpr ⟨h₁,h₂,?_⟩⟩,?_⟩
  · intro j hj k hk eq
    subst k
    exact fresh j hk (mem_union_right _ (List.mem_toFinset.mpr hj))
  intro j hj
  rcases List.mem_append.mp hj with m|m
  · exact miss _ m
  exact fun hit => fresh j m (mem_union_left _ hit)

theorem enlarge (off : i ∉ B) (nd : (i::a).Nodup) :
    i ∉ B ∪ a.toFinset ∧ (B ∪ a.toFinset).card ≤ B.card + a.length := by
  exact ⟨by simp [off,(List.nodup_cons.mp nd).1],
    (card_union_le ..).trans (Nat.add_le_add_left (List.toFinset_card_le _) _)⟩

set_option maxHeartbeats 650000 in
theorem assemble (many : Rich rows i v (2*h)) (up : Upper rows i v h P)
    (low : Lower rows i v h P) (off : i ∉ B) (room : B.card+14 ≤ h) :
    ∃ g, Good rows i v P g ∧ Avoid B g.external := by
  obtain ⟨R,a,above,arr,first⟩ := up B off (by omega)
  have one := arr.2.1
  have al := arr.1
  obtain ⟨off₁,cap₁⟩ := enlarge off one
  rw [List.length_cons] at cap₁
  obtain ⟨b,back,second⟩ := low _ off₁ (by omega)
  have bb := back
  obtain ⟨_,_,_,two,bl⟩ := bb
  obtain ⟨nd₂,avoid₂⟩ := combine one two first second
  obtain ⟨off₂,cap₂⟩ := enlarge off nd₂
  simp only [List.length_append,List.length_cons] at cap₂
  obtain ⟨c,early,third⟩ := many _ off₂ (by omega) .early
  have ee := early
  obtain ⟨_,_,_,three,cl⟩ := ee
  obtain ⟨nd₃,avoid₃⟩ := combine nd₂ three avoid₂ third
  obtain ⟨off₃,cap₃⟩ := enlarge off nd₃
  simp only [List.length_append,List.length_cons] at cap₃
  obtain ⟨S,d,small,fourth⟩ := many _ off₃ (by omega) .small
  obtain ⟨clean,safe⟩ := combine nd₃ small.2.1 avoid₃ fourth
  exact ⟨⟨S,d,R,a,c,b⟩,⟨small,arr,above,early,back,clean⟩,safe⟩

end OnlineReachabilityPreservers.NineFan
