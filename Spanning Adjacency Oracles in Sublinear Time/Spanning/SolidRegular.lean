import Spanning.SolidRare
import Spanning.CloudRegular

namespace Spanning.Lower.Exposure.Connected
open Finset
variable {V : Type} [DecidableEq V] [Fintype V] {s h d q : ℕ}
    {H : Pins V s} {a b p r t : PortPair V s} {A : Finset V}

noncomputable def restricted (H : Pins V s) (a b : PortPair V s) (h : ℕ) (i : Bool) :=
  solidSet (cloud H a b h i)

theorem shown_pair (H : Pins V s) (p a b r : PortPair V s) (i : Bool) :
    part (restricted H a b h i) (reply p) r =
      restricted (insert (p,r) H) a b h i := by
  unfold restricted
  rw [← reveal H p a b r i]
  ext w
  rw [part,mem_filter,in_solid,in_solid,part,mem_filter]
  tauto

theorem fiber_le (ab : (a,b) ∈ H) (cover : Covers H A) (hp : p.1 ∈ A)
    (hr : r.1 ∉ A) (ht : t.1 ∉ A) (i : Bool) :
    (part (restricted H a b h i) (reply p) r).card ≤ (part (restricted H a b h i) (reply p) t).card := by
  obtain ⟨π,ρ,u,v,z⟩ := rename_fresh hr ht
  refine card_le_card_of_injOn (transport π ρ) ?_ (transport_inj π ρ).injOn
  intro w m
  obtain ⟨hw,e⟩ := mem_filter.mp m
  obtain ⟨old,sol⟩ := in_solid.mp hw
  refine mem_filter.mpr ⟨in_solid.mpr ⟨transport_mem ab old π ρ (fun x l => v x (cover x l))
    (fun x => by rw [z,ρ.symm_apply_apply]),w.M.move_solid sol π ρ z⟩,?_⟩
  have q := w.M.move_pair π p
  unfold reply at e
  rw [v p hp,e,u] at q
  exact q

theorem uniform (ab : (a,b) ∈ H) (cover : Covers H A) (hp : p.1 ∈ A)
    (h : ℕ) (i : Bool) :
    ∃ c, ∀ r ∈ fresh A s, (part (restricted H a b h i) (reply p) r).card = c := by
  by_cases e : (fresh A s).Nonempty
  · obtain ⟨t,ht⟩ := e
    refine ⟨(part (restricted H a b h i) (reply p) t).card,fun r hr => ?_⟩
    exact le_antisymm (fiber_le ab cover hp (mem_fresh.mp hr) (mem_fresh.mp ht) i)
      (fiber_le ab cover hp (mem_fresh.mp ht) (mem_fresh.mp hr) i)
  exact ⟨0,fun _ m => (e ⟨_,m⟩).elim⟩

noncomputable def History (a b : PortPair V s) (h q t : ℕ)
    (S T : Finset (World V s)) : Prop :=
  ∃ H A, (a,b) ∈ H ∧ Covers H A ∧ A.card + 2*t ≤ 2*q+2 ∧
    S = restricted H a b h true ∧ T = restricted H a b h false

theorem regularity (size : 2*d*(2*q+3)+2*(2*q+3) ≤ h) :
    Regular World.M World.M (History a b h q) d := by
  constructor
  intro t S T history p
  obtain ⟨H,A,ab,cover,small,rfl,rfl⟩ := history
  dsimp only
  have child (r : PortPair V s) : History a b h q t
      (part (restricted H a b h true) (reply p) r) (part (restricted H a b h false) (reply p) r) := by
    refine ⟨insert (p,r) H,insert p.1 (insert r.1 A),mem_insert_of_mem ab,
      covers_insert H p cover r,?_,shown_pair H p a b r true,shown_pair H p a b r false⟩
    have := card_insert_le p.1 (insert r.1 A)
    have := card_insert_le r.1 A
    omega
  by_cases l : Locked H p
  · obtain ⟨r,eq⟩ := fixed_reply l
    have no (i : Bool) : bad (restricted H a b h i) (reply p) {r} = ∅ := by
      apply eq_empty_of_forall_notMem
      intro w m
      obtain ⟨hw,n⟩ := mem_filter.mp m
      exact n (mem_singleton.mpr (eq w ((in_cloud H a b).mp (in_solid.mp hw).1).2))
    refine ⟨{r},(part (restricted H a b h true) (reply p) r).card,
      (part (restricted H a b h false) (reply p) r).card,?_,?_,?_,?_,fun z _ => child z⟩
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
  have enough := (Nat.add_le_add (Nat.mul_le_mul_left (2*d) smallB) (Nat.mul_le_mul_left 2 smallB)).trans size
  obtain ⟨x,hx⟩ := uniform ab cv hp h true
  obtain ⟨y,hy⟩ := uniform ab cv hp h false
  exact ⟨fresh B s,x,y,hx,hy,solid_rare ab cv hp l enough true,solid_rare ab cv hp l enough false,
    fun z _ => child z⟩

noncomputable def law (a b : PortPair V s) (h : ℕ) (i : Bool) :=
  restricted {(a,b)} a b h i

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
theorem matching_gap (Q : Cells V s Bool) (size : 2*d*(2*q+3)+2*(2*q+3) ≤ h)
    (cost : ∀ i, ∀ w ∈ law a b h i, (Q.run w.M).2 ≤ q) :
    let S := law a b h true
    let T := law a b h false
    d*yes S (decision World.M Q)*T.card ≤
      d*yes T (decision World.M Q)*S.card + 2*q*S.card*T.card :=
  adaptive (regularity size) Q q _ _ (initial a b h q) (cost true) (cost false)

end Spanning.Lower.Exposure.Connected
