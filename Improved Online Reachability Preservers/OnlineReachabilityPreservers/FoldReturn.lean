import OnlineReachabilityPreservers.FoldJoin
import OnlineReachabilityPreservers.CascadeVolume

/-! One set of auxiliary paths suffices to reverse two consecutive steps. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Fold
open Detour OnlineReachabilityPreservers.Span Finset
local notation "Before" => SourceAudit.BeforeIn
variable {n p h k : ℕ} {rows : Fin p → List (Fin n)}
  {T : Fin p → Finset (Fin n)} {i j : Fin p} {x y z u : Fin n}

structure Turn (rows : Fin p → List (Fin n)) (T : Fin p → Finset (Fin n))
    (h : ℕ) (i : Fin p) (x y : Fin n) : Prop where
  live : (T i).Nonempty
  step : Before rows i x y
  back : ∃ m a, Route rows y m a ∧ a.Nodup ∧ a.length ≤ h ∧
    Before rows i m x ∧ ∀ l ∈ a, T l = ∅

theorem Turn.go (s : Turn rows T h i x y) : Trip rows T T x y [i.val+2] 1 :=
  .single s.live s.step

theorem extend (mx : Before rows i z x) (xu : x = u ∨ Before rows i x u) :
    Before rows i z u := by
  rcases xu with rfl|step
  · exact mx
  exact ⟨mx.1,step.2.1,mx.2.2.trans step.2.2⟩

theorem aux {a : List (Fin p)} (r : Route rows x y a) (nd : a.Nodup)
    (le : a.length ≤ h) (dead : ∀ l ∈ a, T l = ∅) : Trip rows T T x y [0] h := by
  intro _
  exact ⟨a,r,nd,le,fun l on => by simp [ticket,dead l on]⟩

theorem Turn.flip (s : Turn rows T h i x y) (xu : x = u ∨ Before rows i x u) :
    Trip rows T T y u [0,i.val+2] (h+1) := by
  obtain ⟨m,a,r,nd,le,mx,off⟩ := s.back
  exact (aux r nd le off).join (.single s.live (extend mx xu))

theorem Turn.pair (s : Turn rows T h i x y) (w : Turn rows T h j y z)
    (ne : i ≠ j) (free : BridgeFree (Before rows) k) (enough : 2*h+2 ≤ k)
    (xu : x = u ∨ Before rows i x u) :
    Trip rows T T z u [0,j.val+2,i.val+2] (2*h+2) := by
  obtain ⟨m,b,r,nb,lb,mx,ob⟩ := s.back
  obtain ⟨v,a,q,na,la,vy,oa⟩ := w.back
  have my := extend mx (.inr s.step)
  have mu := extend mx xu
  have link := (Route.single my).append (.single w.step)
  have dead (l) (on : l ∈ a ++ b) : T l = ∅ :=
    (List.mem_append.mp on).elim (oa l) (ob l)
  have off : List.Disjoint (a ++ b) [i,j] := by
    intro l on hit
    have gone := dead l on
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hit
    rcases hit with rfl|rfl
    · exact s.live.ne_empty gone
    exact w.live.ne_empty gone
  have bound : a.length + b.length + [i,j].length ≤ k := by simp;omega
  intro _
  by_cases dis : List.Disjoint a b
  · have nd : (a ++ j :: b).Nodup := by
      have hj : j ∉ a ++ b := fun f => w.live.ne_empty (dead _ f)
      simp only [List.mem_append,not_or] at hj
      exact clean.mpr ⟨na,List.nodup_cons.mpr ⟨hj.2,nb⟩,List.disjoint_cons_right.mpr ⟨hj.1,dis⟩⟩
    have miss : i ∉ a ++ j :: b := by
      have hi : i ∉ a ++ b := fun f => s.live.ne_empty (dead _ f)
      simpa [ne] using hi
    refine ⟨_,(q.append (.cons vy r)).append (.single mu),
      clean.mpr ⟨nd,by simp,by simpa using miss⟩,by simp;omega,?_⟩
    intro l hit
    simp only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hit
    rcases hit with (f|(rfl|f))|rfl
    · simp [ticket,oa l f]
    · simp [ticket,w.live]
    · simp [ticket,ob l f]
    · simp [ticket,s.live]
  obtain ⟨f,path,nd,len,sub⟩ := splice free q r link na nb (by simp [ne]) off bound dis
  have miss : i ∉ f := fun hit => s.live.ne_empty (dead _ (sub hit))
  refine ⟨_,path.append (.single mu),clean.mpr ⟨nd,by simp,by simpa using miss⟩,by simp;omega,?_⟩
  intro l hit
  rcases List.mem_append.mp hit with on|on
  · simp [ticket,dead l (sub on)]
  obtain rfl := List.mem_singleton.mp on
  simp [ticket,s.live]

end OnlineReachabilityPreservers.Fold
