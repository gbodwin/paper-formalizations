prelude
import Decompose
namespace Host
open JointCover Fabric Paper
variable {V E A : Type} {phys : E → V × V} {g : A → V × V}
  {G : List E} {D U R : List A} {L C C' h W m k : Nat}

theorem list_congr {f g : A → Nat} (he : ∀ a ∈ D, f a = g a) :
    mass D f = mass D g := by
  unfold mass
  rw [List.map_inj_left.mpr he]

variable [DecidableEq E]

theorem combine_embeds [DecidableEq A] (hn : D.Nodup)
    (hp : (U++R).Perm D)
    (hu : ∃ b, Embeds g phys U G L C b)
    (hr : ∃ b, Embeds g phys R G L C' b) :
    ∃ b, Embeds g phys D G L (C+C') b := by
  obtain ⟨f,hf⟩ := hu
  obtain ⟨z,hz⟩ := hr
  let b := fun a => if a ∈ U then f a else z a
  have hd := (List.nodup_append.mp (hp.nodup_iff.mpr hn)).2.2
  have e1 : ∀ a ∈ U, b a = f a := fun a ha => by simp [b,ha]
  have e2 : ∀ a ∈ R, b a = z a := by
    intro a ha
    have h : a ∉ U := fun h' => hd a h' a ha rfl
    simp [b,h]
  refine ⟨b,?_,?_⟩
  · intro a ha
    rcases List.mem_append.mp (hp.mem_iff.mpr ha) with h|h
    · rw [e1 a h]; exact hf.1 a h
    · rw [e2 a h]; exact hz.1 a h
  · intro e
    rw [mjoin,← permMass hp,appMass]
    apply Nat.add_le_add
    · have h := hf.2 e
      rw [mjoin] at h
      exact Nat.le_trans (Nat.le_of_eq (list_congr (fun a ha => by rw [e1 a ha]))) h
    · have h := hz.2 e
      rw [mjoin] at h
      exact Nat.le_trans (Nat.le_of_eq (list_congr (fun a ha => by rw [e2 a ha]))) h

theorem hit_length (e : E) (w : List E) : mass w (hit e) ≤ w.length := by
  calc
    _ ≤ mass w (fun _ => 1) := by
      apply mono
      intro a _
      unfold hit; split <;> decide
    _ = _ := by simp [mconst]

theorem no_hit {e : E} {w : List E} (hne : e ∉ w) : mass w (hit e) = 0 := by
  calc
    _ = mass w (fun _ => 0) := by
      apply list_congr
      intro a ha
      have h : a ≠ e := fun he => hne (he ▸ ha)
      simp [hit,h]
    _ = _ := by simp [mconst]

/-- Greedy packing. No two routed walks share a physical edge.
Within a walk each edge can be repeated, so the certified load is L. -/
theorem pack [DecidableEq A] (phys : E → V × V) (G : List E)
    (g : A → V × V) (D : List A) (L : Nat) (hn : D.Nodup) :
    ∃ U R b, (U++R).Perm D ∧ Embeds g phys U G L L b ∧
      ∀ a ∈ R, ¬ AtMost phys (avoid G (U.flatMap b)) L (g a) := by
  induction D with
  | nil =>
    exact ⟨[],[],fun _ => [],.nil,⟨by simp,fun _ => Nat.zero_le _⟩,by simp⟩
  | cons a D ih =>
    obtain ⟨hna,hnd⟩ := List.nodup_cons.mp hn
    obtain ⟨U,R,b,hp,he,hfar⟩ := ih hnd
    by_cases ok : AtMost phys (avoid G (U.flatMap b)) L (g a)
    · obtain ⟨p,ht,hl,hs⟩ := ok
      let b' := fun z => if z = a then p else b z
      have hneq : ∀ z ∈ U, z ≠ a := by
        intro z hz h
        exact hna (h ▸ hp.mem_iff.mp (List.mem_append.mpr (.inl hz)))
      have heq : (a::U).flatMap b' = p ++ U.flatMap b := by
        have h : U.flatMap b' = U.flatMap b := by
          rw [List.flatMap_def,List.flatMap_def]
          exact congrArg List.flatten (List.map_inj_left.mpr (fun z hz => by simp [b',hneq z hz]))
        rw [List.flatMap_cons,h]
        simp [b']
      refine ⟨a::U,R,b',.cons _ hp,⟨?_,?_⟩,?_⟩
      · intro z hz
        rcases List.mem_cons.mp hz with rfl|hz
        · simpa [b'] using (show Connects phys G L (g z) p from
            ⟨ht,hl,fun e h => (avoid_iff.mp (hs e h)).1⟩)
        · simpa [b',hneq z hz] using he.1 z hz
      · intro e
        rw [heq,appMass]
        by_cases h : e ∈ p
        · rw [no_hit (avoid_iff.mp (hs e h)).2,Nat.add_zero]
          exact Nat.le_trans (hit_length _ _) hl
        · rw [no_hit h,Nat.zero_add]
          exact he.2 e
      · intro z hz h
        rw [heq] at h
        apply hfar z hz
        apply enlarge _ (Nat.le_refl _) h
        intro e hm
        obtain ⟨hG,hN⟩ := avoid_iff.mp hm
        exact avoid_iff.mpr ⟨hG,fun h' => hN (List.mem_append.mpr (.inr h'))⟩
    · refine ⟨U,a::R,b,List.perm_middle.trans (.cons _ hp),he,?_⟩
      intro z hz
      rcases List.mem_cons.mp hz with rfl|hz
      · exact ok
      · exact hfar z hz


variable [DecidableEq V] {vs : List V}

theorem route_rounds (hv : ∀ v, v ∈ vs) (hm : 0 < m) (hk : 0 < k) (hs : vs.length ≤ m^k)
    (hh : 0 < h) (st : Stable phys G vs h k m W)
    (hn : D.Nodup) (hd : ∀ a ∈ D, (g a).1 ≠ (g a).2)
    (near : ∀ a ∈ D, AtMost phys G h (g a)) (hl : ∀ v, load g D v ≤ W)
    (t : Nat) (ht : D.length < 2^t) :
    ∃ b, Embeds g phys D G (span h k) (t*span h k) b := by
  classical
  induction t generalizing D with
  | zero =>
    have he : D = [] := List.length_eq_zero_iff.mp (by rw [Nat.pow_zero] at ht; omega)
    subst D
    exact ⟨fun _ => [],by simp,fun _ => Nat.zero_le _⟩
  | succ t ih =>
    obtain ⟨U,R,b,hp,he,hfar⟩ := pack phys G g D (span h k) hn
    have sub : U.flatMap b ⊆ G := by
      intro e hm'
      obtain ⟨a,ha,hm'⟩ := List.mem_flatMap.mp hm'
      exact (he.1 a ha).2.2 e hm'
    have subR : R ⊆ D := fun _ ha => hp.mem_iff.mp (List.mem_append.mpr (.inr ha))
    have hl' : ∀ v, load g R v ≤ W := by
      intro v
      have h := hl v
      unfold load at h
      rw [← permMass hp,appMass] at h
      unfold load
      exact Nat.le_trans (Nat.le_add_left _ _) h
    have hd' := fun a ha => hd a (subR ha)
    have hnear := fun a ha => near a (subR ha)
    have hhalf := half hv hm hk hs hh st hd' hl' hnear sub hfar
      (length_budget (fun a ha => (he.1 a ha).2.1))
    have hb : R.length < 2^t := by
      rw [Nat.pow_succ,← hp.length_eq,List.length_append] at ht
      exact Nat.lt_of_not_ge (fun hn => Nat.not_le_of_lt ht (by rw [Nat.mul_two]; exact Nat.add_le_add (Nat.le_trans hn hhalf) hn))
    have hnr := (List.nodup_append.mp (hp.nodup_iff.mpr hn)).2.1
    rw [Nat.succ_mul,Nat.add_comm]
    exact combine_embeds hn hp ⟨b,he⟩ (ih hnr hd' hnear hl' hb)

theorem stable_router (hv : ∀ v, v ∈ vs) (hm : 0 < m) (hk : 0 < k)
    (hs : vs.length ≤ m^k) (hh : 0 < h) (st : Stable phys G vs h k m W)
    (t : Nat) (ht : vs.length*W < 2^t) :
    OffDiagonal phys G h W (span h k) (t*span h k) := by
  intro A g D hn hd near load_ok
  exact route_rounds hv hm hk hs hh st hn hd near load_ok t
    (Nat.lt_of_le_of_lt (supply_bound hv load_ok) ht)

/-- Unconditional decomposition into retained edges and a host supporting every
short integral request set. The partition is by membership of edge labels. -/
theorem host_decomposition (phys : E → V × V) (G : List E) (hv : ∀ v, v ∈ vs)
    (hm : 0 < m) (hk : 0 < k) (hs : vs.length ≤ m^k) (hh : 0 < h)
    (t : Nat) (ht : vs.length*W < 2^t) :
    ∃ K H, Split G K H ∧ K.length ≤ allowance vs.length h k m W ∧
      OffDiagonal phys H h W (span h k) (t*span h k) := by
  obtain ⟨K,H,ss,st,hc⟩ := decompose phys G vs h k m W hm
  exact ⟨K,H,ss,hc,stable_router hv hm hk hs hh st t ht⟩

end Host

