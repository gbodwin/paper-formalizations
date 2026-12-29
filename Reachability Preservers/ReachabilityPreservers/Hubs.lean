import ReachabilityPreservers.Policy

namespace ReachabilityPreservers.Density
open Finset
variable {V : Type*} [LinearOrder V] [Fintype V] {G P H Q : Graph V} {d : ℕ}

theorem reduced (G P : Graph V) :
    Preserves G (Search.shrink G P) P ∧ Minimal (Search.shrink G P) P := by
  rw [Search.shrink,Search.reduce_eq]
  obtain ⟨x,y⟩ := prune_spec P (Search.order V) G
  exact ⟨x,fun e h => y e
    (List.mem_flatMap.mpr ⟨e.1,by simp,List.mem_map.mpr ⟨e.2,by simp,rfl⟩⟩) h⟩

def out (G : Graph V) (v : V) := Search.shrink G (({v} : Finset V) ×ˢ (univ : Finset V))

theorem branch (G : Graph V) (v : V) :
    out G v ⊆ G ∧ (∀ w, Reach G v w → Reach (out G v) v w) ∧
    (out G v).card ≤ Fintype.card V := by
  obtain ⟨h,m⟩ := reduced G (({v} : Finset V) ×ˢ (univ : Finset V))
  refine ⟨h.1,fun w => h.2 (v,w) (by simp),?_⟩
  have b (e) (he : e ∈ out G v) : Requires (out G v) (v,e.2) e := by
    obtain ⟨p,hp,r⟩ := m e he
    have s : p.1 = v := mem_singleton.mp (mem_product.mp hp).1
    have y := r.enter
    rw [s] at y
    exact y
  rw [← card_univ]
  exact card_le_card_of_injOn Prod.snd (fun _ _ => mem_univ _) fun _ a _ c z =>
    enter_unique (b _ a) (b _ c) z

def hub (G : Graph V) (v : V) := rev (out (rev G) v) ∪ out G v

theorem hub_spec (G Q : Graph V) (v : V) :
    hub G v ⊆ G ∧ fans G Q v ⊆ served Q (hub G v) ∧ (hub G v).card ≤ 2*Fintype.card V := by
  obtain ⟨a,x,b⟩ := branch (rev G) v
  obtain ⟨l,y,u⟩ := branch G v
  refine ⟨union_subset (rev_sub a) l,?_,(card_union_le _ _).trans ?_⟩
  · intro p hp
    obtain ⟨m,t⟩ := mem_filter.mp hp
    rw [Search.middle_eq,mem_via] at t
    refine mem_filter.mpr ⟨m,(Search.from_spec _ _ _).mpr ?_⟩
    exact (liftReach subset_union_left (flipReach (x _ (flipReach t.1)))).trans
      (liftReach subset_union_right (y _ t.2))
  rw [two_mul]
  exact Nat.add_le_add (card_image_le.trans b) u

def kernel (G P : Graph V) (d : ℕ) :=
  Search.shrink G (closePairs G (active G P) d)

def direct (G P : Graph V) (d : ℕ) : Policy V :=
  ⟨fun _ => kernel G P d,fun _ => hub G⟩

def lower (G P : Graph V) :=
  max ((active G P).image Prod.fst).card ((active G P).image Prod.snd).card

theorem lower_bound (pr : Preserves G H P) : lower G P ≤ H.card := by
  obtain ⟨s,t⟩ := terminals pr (active G P) ((filter_subset _ _).trans (filter_subset _ _))
    (fun _ hp => ⟨(mem_filter.mp hp).2,live_path ⟨by rfl,fun _ _ => id⟩ hp⟩)
  exact max_le s t

def admits (G P : Graph V) (d : ℕ) :=
  let k := Search.tuning (Fintype.card V)
  (kernel G P d).card ≤ k*lower G P ∧ ∀ v, (hub G v).card ≤ 2*d*k

instance (G P : Graph V) (d : ℕ) : Decidable (admits G P d) := by
  unfold admits
  dsimp only
  infer_instance

theorem available (wide : Fintype.card V ≤ d*Search.tuning (Fintype.card V))
    (far : ∀ p ∈ active G P, p.2 ∉ layer G p.1 d) : admits G P d := by
  have z : kernel G P d = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro e he
    obtain ⟨p,m,_⟩ := (reduced G (closePairs G (active G P) d)).2 e he
    exact far p (mem_filter.mp m).1 (mem_filter.mp m).2
  refine ⟨by simp [z],fun v => (hub_spec G P v).2.2.trans ?_⟩
  rw [mul_assoc]
  exact Nat.mul_le_mul_left _ wide

theorem direct_cert (pr : Preserves G H P) (ok : admits G P d) :
    (direct G P d).certified G P H d 1 := by
  intro Q m
  have sub := ((direct G P d).inspected G P m).1
  constructor
  · intro h
    have b := (reduced G (closePairs G (active G P) d)).1
    have incl : closePairs H Q d ⊆ served Q (kernel G P d) := by
      intro p hp
      obtain ⟨u,r⟩ := mem_filter.mp hp
      have w := layer_sub pr.1 _ _ r
      exact mem_filter.mpr ⟨u,(Search.from_spec _ _ _).mpr
        (b.2 _ (mem_filter.mpr ⟨sub u,w⟩) (sound w))⟩
    refine ⟨b.1,h.trans (Nat.mul_le_mul (by decide) (card_le_card incl)),?_⟩
    rw [one_mul]
    exact ok.1.trans (Nat.mul_le_mul_left _ (lower_bound pr))
  · intro v t
    obtain ⟨s,b,_⟩ := hub_spec G Q v
    have incl : fans H Q v ⊆ fans G Q v := by
      intro p hp
      obtain ⟨u,r⟩ := mem_filter.mp hp
      rw [Search.middle_eq,mem_via] at r
      apply mem_filter.mpr
      rw [Search.middle_eq,mem_via]
      exact ⟨u,liftReach pr.1 r.1,liftReach pr.1 r.2⟩
    have x := card_le_card (incl.trans b)
    rw [mul_one]
    exact ⟨⟨s,t.trans_le x⟩,Nat.mul_le_mul (ok.2 v) x⟩

def extract (G P : Graph V) (d : ℕ) := solve G P (direct G P d).menu

theorem tractable (pr : Preserves G H P) (pos : 0 < d) (ok : admits G P d) :
    Preserves G (extract G P d) P ∧
    (extract G P d).card ≤ factor (Fintype.card V) 1*Search.tuning (Fintype.card V)*H.card :=
  Policy.guarantee pr pos (direct_cert pr ok)

theorem polylog {n b : ℕ} (hn : 0 < n) (hb : 0 < b) :
    factor n 1 ^ b ≤ 24^b*b^b*n := by
  have l : 1 ≤ bits n := Nat.succ_pos _
  have t : factor n 1 ≤ 24*bits n := by unfold factor; omega
  apply (Nat.pow_le_pow_left t b).trans
  rw [mul_pow,mul_assoc]
  exact Nat.mul_le_mul_left _ (log_absorb hn hb)

variable [Nonempty V]

theorem ratio (pr : Preserves G H P) (pos : 0 < d) (ok : admits G P d) {b : ℕ} (hb : 0 < b) :
    let n := Fintype.card V
    Preserves G (extract G P d) P ∧
    (extract G P d).card^(7*b) ≤ coefficient b (24^b*b^b) * n^(4*b+7) * H.card^(7*b) := by
  have hn : 0 < Fintype.card V := Fintype.card_pos
  obtain ⟨m,t⟩ := tractable pr pos ok
  exact ⟨m,absorb hn hb (Search.tune hn).2.2 (polylog hn hb)
    (t.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))))⟩

theorem long_only (pr : Preserves G H P)
    (far : ∀ p ∈ active G P, p.2 ∉ layer G p.1 (Fintype.card V/Search.tuning (Fintype.card V)+1)) :
    let n := Fintype.card V
    let k := Search.tuning n
    let A := extract G P (n/k+1)
    Preserves G A P ∧ A.card ≤ factor n 1*k*H.card := by
  apply tractable pr (Nat.succ_pos _) (available _ far)
  rw [Nat.succ_mul]
  exact (Nat.lt_div_mul_add (Search.tune Fintype.card_pos).1).le
end ReachabilityPreservers.Density
