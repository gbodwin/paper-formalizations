import OnlineReachabilityPreservers.ZoneHaloChoice

/-! Consequences of half exclusion and the absence of short directed cycles. -/

set_option autoImplicit false
namespace OnlineReachabilityPreservers.SevenRanks
open Finset Detour
local notation "Before" => SourceAudit.BeforeIn
variable {n p : ℕ} {rows kept : Fin p → List (Fin n)}
  {P A B C D E R S : Fin p} {x y z u v w t : Fin n}

structure Base (rows : Fin p → List (Fin n)) : Prop where
  simple : ∀ i, (rows i).Nodup
  free : HalfBridgeFree (Before rows) 7
  safe : NoCycle rows 2

def Last (R : Fin p) (t : Fin n) (j : Fin p) (x : Fin n) := x = t → j < R

theorem Base.ban {l : List (Fin p)} (h : Base rows) (d : Before rows R x t)
    (r : Guarded rows (Last R t) x t l) (nd : l.Nodup) (off : R ∉ l)
    (size : l.length ≤ 6) : False := by
  obtain ⟨q,short,b,id,last⟩ := r.bridge nd off d (show l.length+1 ≤ 7 by omega)
  exact h.free short b (by rw [id]; exact last rfl)

theorem Base.noParallel (h : Base rows) (e : Before rows A x y) (f : Before rows B x y)
    (lt : A < B) : False :=
  h.ban f (.cons ⟨e,fun _ => lt⟩ (.nil _)) (by simp) (by simp [lt.ne']) (by simp)

theorem Base.one (h : Base rows) (ne : A ≠ B) (ax : x ∈ rows A) (bx : x ∈ rows B)
    (ay : y ∈ rows A) (by' : y ∈ rows B) : x = y := by
  have drop {s t} (a : Before rows A s t) (bs : s ∈ rows B) (bt : t ∈ rows B) : False := by
    rcases listBefore_total (paths := rows) bs bt (listBefore_ne a) with b|b
    · rcases ne.lt_or_gt with less|less
      · exact h.noParallel a b less
      exact h.noParallel b a less
    exact h.safe a (.single b) (by simp) (by simp [ne]) (by simp)
  by_contra diff
  rcases listBefore_total (paths := rows) ax ay diff with a|a
  · exact drop a bx by'
  exact drop a by' bx

theorem Base.notOn (h : Base rows) (ne : A ≠ P) (e : Before rows A x y)
    (on : x ∈ rows P) (last : y ∈ rows P) : False :=
  listBefore_ne e (h.one ne e.1 on e.2.1 last)

theorem Base.triangle (h : Base rows) (xy : Before rows P x y)
    (yz : Before rows A y z) (zx : Before rows B z x)
    (pa : P ≠ A) (pb : P ≠ B) (ab : A ≠ B) : False :=
  h.safe xy (.cons yz (.single zx)) (by simp [ab]) (by simp [pa,pb]) (by simp)

noncomputable def score (rows : Fin p → List (Fin n)) (F : Test n p) (i : Fin p) (x : Fin n) :=
  rowStartRank rows i (fun y => ∃ l, F i x y l)

theorem score_ge {F : Test n p} {l : List (Fin p)} (on : y ∈ rows P) (hit : F P x y l) :
    (rows P).idxOf y ≤ score rows F P x :=
  le_rowStartRank _ on ⟨l,hit⟩

theorem Saved.bound {F : Test n p} (s : Saved rows kept F)
    (input : ∀ ⦃i u v l⦄, F i u v l → Before rows i v u)
    (start : x ∈ kept P) (on : y ∈ rows P)
    (test : ∀ ⦃w b⦄, F P x w b → (∀ j ∈ b, kept j = []) → Before rows P y w → False) :
    score rows F P x ≤ (rows P).idxOf y := by
  apply rowStartRank_le _ on
  rintro z ⟨l,f⟩ yz
  obtain ⟨w,b,le,h,off⟩ := s start f
  exact test h off ⟨on,(input h).1,yz.2.2.trans_le le⟩

theorem apart {l : List (Fin p)} (off : ∀ j ∈ l, kept j = []) (on : x ∈ kept A) : A ∉ l :=
  fun h => by rw [off A h] at on; simp at on

end OnlineReachabilityPreservers.SevenRanks
