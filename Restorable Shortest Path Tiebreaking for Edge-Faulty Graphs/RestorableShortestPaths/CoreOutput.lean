import RestorableShortestPaths.CoreWire

/-!
# The distributed output is the exact union of parent edges

A child learns its selected incoming arcs directly from its labels. To
inform the opposite endpoint without a termination round or a known
diameter, each broadcast can carry one additional bit on the port to
the selected parent. Every such bit marks a final parent because a source
is broadcast only at its exact slot. Receivers remember the disjunction
of those bits. Every selected undirected edge is known at both endpoints.
-/

namespace RestorableShortestPaths.Distributed

open Binary

variable {n bits k D : Nat} {G : Graph (Fin n)} {w : Arc (Fin n) → Int}
    {π : Scheme (Fin n)} {ρ : Family (Fin n)} {S : Finset (Fin n)} {s x y : Fin n}
    {net : Inputs n} {R : State n}

def parents (r : Row n) : Finset (Fin n) :=
  Finset.univ.filter fun y => ∃ s, (r s).bind Label.parent = some y

def selected (R : State n) : Finset (Arc (Fin n)) :=
  Finset.univ.biUnion fun x => (parents (R x)).image (fun y => (y,x))

theorem mem_selected :
    (y,x) ∈ selected R ↔ ∃ s, (R x s).bind Label.parent = some y := by
  simp [selected,parents]

theorem parent_iff (hw : Walk G s x (π s x)) :
    (label w (π s x)).parent = some y ↔ Ends (π s x) y x := by
  simp only [label,Option.map_eq_some_iff]
  constructor
  · rintro ⟨⟨z,t⟩,he,hz⟩
    change z = y at hz
    subst z
    obtain ⟨p,hp⟩ := List.getLast?_eq_some_iff.mp he
    rw [hp] at hw
    obtain ⟨_,_,hh⟩ := hw.split
    have ht := hh.uncons.2.2.nil_eq
    subst t
    exact ⟨_,hp⟩
  · intro he
    exact ⟨(y,x),List.getLast?_eq_some_iff.mpr he,rfl⟩

theorem selected_reference (hg : Generated G w (ρ [])) (S : Finset (Fin n)) :
    selected (reference G w (ρ []) S) = overlay G ρ 0 S := by
  ext ⟨y,x⟩
  rw [mem_selected,mem_overlay]
  constructor
  · rintro ⟨s,hs⟩
    obtain ⟨a,ha,hp⟩ := Option.bind_eq_some_iff.mp hs
    obtain ⟨hm,hr,rfl⟩ := reference_iff.mp ha
    exact ⟨s,hm,[],by simp [Valid],Nat.le_refl _,hr,(parent_iff (hg.hit hr).shortest.walk).mp hp⟩
  · rintro ⟨s,hs,F,_,hf,hr,he⟩
    obtain rfl := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hf)
    change Reach G s x at hr
    exact ⟨s,Option.bind_eq_some_iff.mpr
      ⟨_,reference_hit hs hr _ _,(parent_iff (hg.hit hr).shortest.walk).mpr he⟩⟩

theorem count_zero (G : Graph (Fin n)) (ρ : Family (Fin n)) (S : Finset (Fin n)) :
    (overlay G ρ 0 S).card ≤ S.card*n := by
  have hsub : overlay G ρ 0 S ⊆ S.biUnion (fun s => overlay G ρ 0 {s}) := by
    rintro ⟨x,y⟩ h
    obtain ⟨s,hs,F,hv,hf,hr,he⟩ := mem_overlay.mp h
    exact Finset.mem_biUnion.mpr ⟨s,hs,mem_overlay.mpr
      ⟨_,Finset.mem_singleton_self _,F,hv,hf,hr,he⟩⟩
  apply (Finset.card_le_card hsub).trans
  apply Finset.card_biUnion_le.trans
  calc
    _ ≤ ∑ _s ∈ S, n := Finset.sum_le_sum (fun s _ => by simpa using tree_count G ρ s)
    _ = _ := by simp

def confirm (r : Row n) (s y : Fin n) : Bool :=
  decide ((r s).bind Label.parent = some y)

def stamped (bits k : Nat) (r : Row n) (y : Fin n) : Option Bits :=
  (emit bits k r).map fun p => confirm r p.source y :: wire p

theorem stamp_payload (bits k : Nat) (r : Row n) (y : Fin n) :
    (stamped bits k r y).map List.tail = broadcast bits k r := by
  unfold stamped broadcast
  cases emit bits k r <;> rfl

theorem stamp_length {r : Row n} {bs : Bits} (h : stamped bits k r y = some bs) :
    bs.length ≤ 2*n.log2 + 5 + bits := by
  obtain ⟨p,_,rfl⟩ := Option.map_eq_some_iff.mp h
  rw [List.length_cons]
  have := wire_length p
  omega

def heard (net : Inputs n) (bits : Nat) (S : Finset (Fin n)) (x y : Fin n) (K : Nat) : Bool :=
  (List.range K).any fun i =>
    ((stamped bits i (live net bits S i x) y).bind List.head?) == some true

theorem heard_iff (hg : Generated G w π) (hn : Incoming G w net) (hf : Fits G w π bits)
    (hD : Diameter G D) (S : Finset (Fin n)) (x y : Fin n) (hk : D + S.card ≤ k) :
    heard net bits S x y k = true ↔ (y,x) ∈ selected (reference G w π S) := by
  rw [heard,List.any_eq_true,mem_selected]
  constructor
  · rintro ⟨i,_,hi⟩
    rw [stamped,live_eq] at hi
    cases he : emit bits i (run net bits S i x) with
    | none => simp [he] at hi
    | some p =>
      obtain ⟨s,hs,hr,hd,rfl⟩ := ((valid_run hg hn hf S i).emit_iff hg).mp he
      have href := reference_hit hs hr w π
      have hready := ((valid_run hg hn hf S i).current hg x).ready href hd.le
      refine ⟨s,?_⟩
      simpa [he,confirm,packet,hready,href] using hi
  · rintro ⟨s,hs⟩
    obtain ⟨a,ha,hp⟩ := Option.bind_eq_some_iff.mp hs
    obtain ⟨hm,hr,rfl⟩ := reference_iff.mp ha
    let i := deadline G w π S x s
    have hi : i < k := by
      have h₁ := deadline_bound hg hD hm hr
      have h₂ := Finset.card_pos.mpr ⟨_,hm⟩
      unfold i
      omega
    have hi' := valid_run hg hn hf S i
    have he : emit bits i (run net bits S i x) = some (packet bits s (label w (π s x))) :=
      (hi'.emit_iff hg).mpr ⟨_,hm,hr,rfl,rfl⟩
    have hready := (hi'.current hg x).ready ha (Nat.le_refl _)
    exact ⟨i,List.mem_range.mpr hi,by simp [stamped,live_eq,he,confirm,packet,hready,hp]⟩

theorem both_endpoints (hg : Generated G w π) (hn : Incoming G w net) (hf : Fits G w π bits)
    (hD : Diameter G D) (S : Finset (Fin n)) (x y : Fin n) (hk : D + S.card ≤ k) :
    (graphOf (selected (live net bits S k))).adj x y ↔ x ≠ y ∧
      (heard net bits S y x k = true ∨ y ∈ parents (live net bits S k x)) := by
  rw [live_eq,run_exact hg hn hf hD _ (by omega),heard_iff hg hn hf hD S y x hk]
  simp only [graphOf,mem_selected,parents,Finset.mem_filter,Finset.mem_univ,true_and]

theorem live_preserver (hg : Generated G w (ρ [])) (hn : Incoming G w net)
    (hf : Fits G w (ρ []) bits) (hD : Diameter G D)
    (hr : RPTS G 1 ρ) (hc : FamilyConsistent G 1 ρ) (ha : Restorable G 1 ρ)
    (S : Finset (Fin n)) (hk : D + S.card - 1 ≤ k) :
    let A := selected (live net bits S k)
    A.card ≤ S.card*n ∧ Preserver G (graphOf A) S S 1 := by
  dsimp only
  rw [live_eq,run_exact hg hn hf hD _ hk,selected_reference hg]
  exact ⟨count_zero G ρ S,theorem31_correct (f := 0) hr hc ha S⟩

end RestorableShortestPaths.Distributed
