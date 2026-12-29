import Spanning.CloudRare
import Spanning.AdaptiveGap

namespace Spanning.Lower.Exposure
open Finset
variable {V : Type} [DecidableEq V] [Fintype V] {s h d q : ℕ}
    {a b : PortPair V s}

noncomputable def History (a b : PortPair V s) (h q t : ℕ)
    (S T : Finset (World V s)) : Prop :=
  ∃ H A, (a,b) ∈ H ∧ Covers H A ∧ A.card + 2*t ≤ 2*q+2 ∧
    S = cloud H a b h true ∧ T = cloud H a b h false

omit [DecidableEq V] [Fintype V] in
theorem fixed_reply {H : Pins V s} {p : PortPair V s} (known : Locked H p) :
    ∃ r, ∀ w : World V s, Fits H w → reply p w = r := by
  obtain ⟨u,m,e|e⟩ := known
  · subst p
    exact ⟨u.2,fun _ hw => hw u m⟩
  · subst p
    refine ⟨u.1,fun w hw => ?_⟩
    unfold reply
    rw [← hw u m,w.M.inv]

theorem regularity (size : d*(2*q+3)+(2*q+3) ≤ h) :
    Regular World.M World.M (History a b h q) d := by
  constructor
  intro t S T history p
  obtain ⟨H,A,ab,cover,small,rfl,rfl⟩ := history
  dsimp only
  have child (r : PortPair V s) : History a b h q t
      (part (cloud H a b h true) (reply p) r) (part (cloud H a b h false) (reply p) r) := by
    refine ⟨insert (p,r) H,insert p.1 (insert r.1 A),mem_insert_of_mem ab,
      covers_insert H p cover r,?_,reveal H p a b r true,reveal H p a b r false⟩
    have := card_insert_le p.1 (insert r.1 A)
    have := card_insert_le r.1 A
    omega
  by_cases l : Locked H p
  · obtain ⟨r,eq⟩ := fixed_reply l
    have no (i : Bool) : bad (cloud H a b h i) (reply p) {r} = ∅ := by
      apply eq_empty_of_forall_notMem
      intro w m
      obtain ⟨hw,n⟩ := mem_filter.mp m
      exact n (mem_singleton.mpr (eq w ((in_cloud H a b).mp hw).2))
    refine ⟨{r},(part (cloud H a b h true) (reply p) r).card,
      (part (cloud H a b h false) (reply p) r).card,?_,?_,?_,?_,fun z _ => child z⟩
    · intro z hz
      rw [mem_singleton.mp hz]
      rfl
    · intro z hz
      rw [mem_singleton.mp hz]
      rfl
    · change d*(bad _ (reply p) {r}).card ≤ _
      simp [no]
    · change d*(bad _ (reply p) {r}).card ≤ _
      simp [no]
  let B := insert p.1 A
  have cv : Covers H B := fun x m => mem_insert_of_mem (cover x m)
  have hp : p.1 ∈ B := mem_insert_self ..
  have smallB : B.card ≤ 2*q+3 := by
    have e : B.card ≤ A.card+1 := card_insert_le ..
    omega
  have enough := (Nat.add_le_add (Nat.mul_le_mul_left d smallB) smallB).trans size
  obtain ⟨x,hx⟩ := uniform ab cv hp h true
  obtain ⟨y,hy⟩ := uniform ab cv hp h false
  exact ⟨fresh B s,x,y,hx,hy,rare ab cv hp l enough true,rare ab cv hp l enough false,
    fun z _ => child z⟩

noncomputable def law (a b : PortPair V s) (h : ℕ) (i : Bool) :=
  cloud {(a,b)} a b h i

theorem initial (a b : PortPair V s) (h q : ℕ) :
    History a b h q q (law a b h true) (law a b h false) := by
  refine ⟨{(a,b)},{a.1,b.1},mem_singleton_self _,?_,?_,rfl,rfl⟩
  · rintro x ⟨u,m,z⟩
    obtain rfl := mem_singleton.mp m
    rcases z with rfl|rfl <;> simp
  · have e := card_insert_le a.1 ({b.1} : Finset V)
    rw [card_singleton] at e
    omega

/-- The two distributions are exact finite sets. Neither the transcript
law nor a bound on its distance is assumed. -/
theorem matching_gap (Q : Cells V s Bool) (size : d*(2*q+3)+(2*q+3) ≤ h)
    (cost : ∀ i, ∀ w ∈ law a b h i, (Q.run w.M).2 ≤ q) :
    let S := law a b h true
    let T := law a b h false
    d*yes S (decision World.M Q)*T.card ≤
      d*yes T (decision World.M Q)*S.card + 2*q*S.card*T.card :=
  adaptive (regularity size) Q q _ _ (initial a b h q) (cost true) (cost false)

end Spanning.Lower.Exposure
