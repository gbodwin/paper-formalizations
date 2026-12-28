import RestorableShortestPaths.CoreWindowRounds

/-!
# Certificates for all auxiliary communications in the physical searches

These predicates tie the actual stage memories to the bounded queues.
The base and intermediate table costs are justified by record counts
and frame lengths. The clock, packet and local-access proofs apply to
these same memories, including inactive-key fallbacks.
-/

namespace RestorableShortestPaths.Distributed.Truncated

variable {n m q bits L B H T j cap σ : Nat} {s x y : Fin n} {e : Arc (Fin n)}
  {A : State n} {net : Inputs n} {S : Finset (Fin n)} {G : Graph (Fin n)}
  {w : Arc (Fin n) → Int} {ρ : Family (Fin n)}
  {a : Shift (addresses₁ n) q} {r : Record n}

structure Frameable (bits H cap : Nat) (R : Fin m → Option (Record n)) : Prop where
  count : (present R).card ≤ cap
  small : ∀ i r, R i = some r → Small bits H r

theorem Frameable.frames {R : Fin m → Option (Record n)} (h : Frameable bits H cap R)
    (s : Fin n) :
    ((batch cap R).map (fun p => (encodeRecord bits p.1 s p.2).length)).sum ≤ cap*(H+2) := by
  let slots := fun r : Record n => r.trail.length+2
  have hh : ((batch cap R).map (fun p => (encodeRecord bits p.1 s p.2).length)) =
      ((batch cap R).map (fun p => slots p.2)) := by
    apply List.map_congr_left
    intro p _
    simp [encodeRecord,slots]
  rw [hh]
  exact batch_frames slots R (fun i r he => Nat.add_le_add_right (h.small i r he).length _)

theorem Frameable.receive {R : Fin m → Option (Record n)} (h : Frameable bits H cap R)
    (s : Fin n) (i : Fin m) :
    ((batch cap R).lookup i).bind (fun r => decodeRecord n m bits (encodeRecord bits i s r)) =
      (R i).map (fun r => (i,s,r)) := by
  rw [batch_lookup h.count]
  cases he : R i with
  | none => rfl
  | some r => exact record_decode i s (h.small i r he)

structure Preparation (G : Graph (Fin n)) (A : State n) (a : Shift (addresses₁ n) q)
    (bits σ H : Nat) : Prop where
  port : ∀ {s x y}, (basePlan (row A s)).parent x = some y → G.adj y x
  offer : ∀ x y, (present (Offers A a x y)).card ≤ σ
  offered : ∀ {s x y}, (basePlan (row A s)).parent x = some y →
    (batch σ (Offers A a y x)).lookup s = some (privateWord a y x s)
  ancestors : ∀ x j, j < H → (present (fun s => marked A a s j x)).card ≤ σ
  table : ∀ x, Frameable bits H σ (baseTable A H x)

theorem ExactRows.prepared (h : ExactRows G ρ w S A) (hg : Generates G 3 w ρ)
    (hw : FamilyFits G ρ w 3 bits) (hs : S.card ≤ σ) (a : Shift (addresses₁ n) q)
    (H : Nat) : Preparation G A a bits σ H := by
  have h₀ : Generated G w (ρ []) := hg [] (by simp [Valid]) (Nat.zero_le _)
  have hf : Fits G w (ρ []) bits := hw [] (by simp [Valid]) (Nat.zero_le _)
  exact ⟨fun hy => (h.base_port h₀ hy).2.1,fun x y => (h.offer_count a x y).trans hs,
    fun hy => h.offer_at_parent h₀ a hy hs,fun x j _ => (h.mark_count h₀ a x j).trans hs,
    fun x => ⟨(h.table_count x H).trans hs,fun _ _ he => h.base_small h₀ hf he⟩⟩

structure Delayed (G : Graph (Fin n)) (A : State n) (net : Inputs n)
    (bits σ L cap : Nat) (a : Shift (addresses₁ n) q) : Prop where
  prepare : Preparation G A a bits σ (stored L (2*L))
  offsets : ∀ fallback, LocalShifts (singles A net bits L (2*L)) a
    (recovered A a (width L (2*L)) fallback)
  safe : NoOverflow (singles A net bits L (2*L)) (L+2*L) cap a
  localResult : ∀ fallback, localRun (singles A net bits L (2*L)) (L+2*L) cap
    (recovered A a (width L (2*L)) fallback) (L+2*L+q) = run₁ A net bits L (2*L) cap a

theorem ExactRows.delayed (h : ExactRows G ρ w S A) (hg : Generates G 3 w ρ)
    (hw : FamilyFits G ρ w 3 bits) (hs : S.card ≤ σ)
    (ha : NoOverflow (singles A net bits L (2*L)) (L+2*L) cap a) :
    Delayed G A net bits σ L cap a := by
  have h₀ : Generated G w (ρ []) := hg [] (by simp [Valid]) (Nat.zero_le _)
  exact ⟨h.prepared hg hw hs _ _,h.recovered h₀ a,ha,h.run₁_local h₀ a⟩

structure Serial (G : Graph (Fin n)) (A : State n) (net : Inputs n)
    (bits σ T : Nat) : Prop where
  prepare : Preparation G A (plain _) bits σ (stored (stored T (4*T)) (4*T))
  first : NoOverflow (singles A net bits (stored T (4*T)) (4*T)) (stored T (4*T)+4*T)
    (capacity₁ σ (stored T (4*T)) (4*T)) (plain _)
  relayPort : let H := stored T (4*T)
              let U := run₁ A net bits H (4*T) (capacity₁ σ H (4*T)) (plain _)
              ∀ s e x y, (plan₁ A U s e H (4*T) H).parent x = some y → G.adj y x
  signals : let H := stored T (4*T)
            let cap := capacity₁ σ H (4*T)
            let U := run₁ A net bits H (4*T) cap (plain _)
            ∀ x j, j < H → (present (relay A U H (4*T) H j x)).card ≤ cap
  frames : let H := stored T (4*T)
           let cap := capacity₁ σ H (4*T)
           let U := run₁ A net bits H (4*T) cap (plain _)
           ∀ x, Frameable bits H cap (records A U H (4*T) x)
  final : let H := stored T (4*T)
          let U := run₁ A net bits H (4*T) (capacity₁ σ H (4*T)) (plain _)
          NoOverflow (nextJobs A U net bits T (4*T)) (T+4*T) (capacity₂ σ T (4*T)) (plain _)

theorem ExactRows.serial (h : ExactRows G ρ w S A) (hg : Generates G 3 w ρ)
    (hn : Incoming G w net) (hw : FamilyFits G ρ w 3 bits) (hs : S.card ≤ σ)
    (T : Nat) : Serial G A net bits σ T := by
  have h₀ : Generated G w (ρ []) := hg [] (by simp [Valid]) (Nat.zero_le _)
  have h₁ := serial_one (net := net) (bits := bits) (L := stored T (4*T)) (B := 4*T) h h₀ hs
  refine ⟨h.prepared hg hw hs _ _,h₁,?_,?_,?_,?_⟩
  · exact fun _ _ _ _ hy => h.relay_port hg hn (by decide) hw h₁ hy
  · exact fun x _ _ => sparse_count _ h h₀ hs x _ _
  · exact fun x => ⟨sparse_count _ h h₀ hs x _ _,fun _ _ he =>
      h.records_small hg hn (by decide) hw h₁ he⟩
  · dsimp only
    rw [nextJobs_eq h₁]
    exact serial_two h hg hn (by decide) hw hs

end RestorableShortestPaths.Distributed.Truncated
