import RestorableShortestPaths.ReceivedClock

/-!
# Extensional locality of each preprocessing slot

Changing the network and all nonlocal random data leaves the outgoing
packet unchanged whenever this vertex sees exactly the same earlier
packets on its ports, has its own earlier output, and retains its own
private data. The premise is strictly earlier than the send.
-/
namespace RestorableShortestPaths.Schedule.Setup

open Parameters Padding.Flood Private

variable {n m a c C d t : Nat} [NeZero n] {A B : Ports n} {v : Fin n}

def Near (A : Ports n) (v u : Fin n) := u=v ∨ u ∈ A v

omit [NeZero n] in
theorem step_congr {p q : Fin n → Nat} (ha : A v = B v)
    (he : ∀ u, Near A v u → p u = q u) :
    step A n p v = step B n q v := by
  have hh : offers A p n v = offers B q n v := by
    unfold offers
    rw [← ha,he v (Or.inl rfl)]
    congr 1
    exact Finset.image_congr (fun u hu => congrArg (· + n) (he u (Or.inr hu)))
  unfold step
  congr 1

theorem parent_congr {p q : Fin n → Nat} (ha : A v = B v)
    (he : ∀ u, Near A v u → p u = q u) :
    parent A p v = parent B q v := by
  have h0 := he v (Or.inl rfl)
  have hh : (A v).filter (fun u => p u+n = p v) = (B v).filter (fun u => q u+n = q v) := by
    ext u
    by_cases hu : u ∈ A v
    · simp [← ha,hu,h0,he u (Or.inr hu)]
    · simp [← ha,hu]
  unfold parent
  rw [hh,h0]

omit [NeZero n] in
theorem test_congr {p q : Fin n → Fin n} (ha : A v = B v)
    (he : ∀ u, Near A v u → p u = q u)
    (ht : ∀ u, Near A v u → Padding.Local.test A p t u = Padding.Local.test B q t u) :
    Padding.Local.test A p (t+1) v = Padding.Local.test B q (t+1) v := by
  apply Bool.eq_iff_iff.mpr
  rw [Padding.Local.test_next,Padding.Local.test_next,← ha,he v (Or.inl rfl),ht v (Or.inl rfl)]
  exact and_congr_right fun _ => forall_congr' fun u => forall_congr' fun hu => by
    rw [he u (Or.inr hu),ht u (Or.inr hu)]

abbrev Input (n m a c C : Nat) :=
  Draw n (degree n a c) (rawWidth n m a c C) c

abbrev Seed (n m a c C : Nat) := ZMod (modulus n m a c C)

variable {i : Fin (layerCount n c)} {x y : Input n m a c C}

def here (i : Fin (layerCount n c)) (x y : Input n m a c C) (v : Fin n) :=
  x.1 v = y.1 v ∧
  ∀ j, x.2 (finProdFinEquiv (i,v),j) = y.2 (finProdFinEquiv (i,v),j)

def earlier (A B : Ports n) (i : Fin (layerCount n c)) (x y : Input n m a c C)
    (d : Nat) (v : Fin n) (t : Nat) :=
  ∀ u, Near A v u → ∀ s, s < t → layer A i x d u s = layer B i y d u s

theorem label_read (A : Ports n) (i : Fin (layerCount n c)) (x : Input n m a c C)
    (d : Nat) (v : Fin n) (ht : t ≤ radius n d) :
    number (Alpha n m a c d C) (layer A i x d v t) =
    run A n (label (2*d+1) (Padding.Execution.decode x.1 i)) t v := by
  simp only [layer,ite_eq_left ht,number_inject,word]

theorem labels_congr (hp : earlier A B i x y d v t) (ht : radius n d < t)
    (u : Fin n) (hu : Near A v u) :
    labels A (2*d+1) (Padding.Execution.decode x.1 i) u =
    labels B (2*d+1) (Padding.Execution.decode y.1 i) u := by
  rw [← last_word (i := i) (x := x),← last_word (i := i) (x := y),hp u hu _ ht]

def coinSeed (i : Fin (layerCount n c)) (x : Input n m a c C) (u : Fin n) :=
  seedTape (N := modulus n m a c C) x.2 (finProdFinEquiv (i,u))

def forest (A : Ports n) (i : Fin (layerCount n c)) (x : Input n m a c C) (d : Nat) :=
  formed A (2*d+1) (Padding.Execution.decode x.1 i)

def toBits (d : Nat) (z : Seed n m a c C) :=
  inject (Alpha n m a c d C) field_le ((ZMod.finEquiv _).symm z)

omit [NeZero n] in
theorem code_inj (d : Nat) : Function.Injective (toBits (n := n) (m := m)
    (a := a) (c := c) (C := C) d) := by
  intro z w he
  have hh := congrArg (fun bs => number (Alpha n m a c d C) (some bs)) he
  simp only [toBits,number_inject] at hh
  exact (ZMod.finEquiv _).symm.injective (Fin.ext hh)

theorem signal_read (A : Ports n) (i : Fin (layerCount n c)) (x : Input n m a c C)
    (d : Nat) (u : Fin n) (ht : t < radius n d + degree n a c) :
    layer A i x d u (radius n d+1+t) =
      (signal (forest A i x d) (coinSeed i x) t u).map (toBits d) := by
  have h₁ : ¬ radius n d + 1 + t ≤ radius n d := by omega
  have h₂ : radius n d + 1 + t < radius n d+1+(radius n d+degree n a c) := by omega
  simp only [layer,ite_eq_right h₁,ite_eq_left h₂,Nat.add_sub_cancel_left]
  rfl

omit [NeZero n] in
theorem speak_congr {W : Type*} {k : Nat} {f g : Forest n}
    {p q : Fin n → Fin k → W} {r s : Fin n → Option W}
    (hd : f.depth v = g.depth v) (he : f.parent v = g.parent v) (hw : p v = q v)
    (hp : ∀ u, f.parent v = some u → r u = s u) :
    speak f p r t v = speak g q s t v := by
  unfold speak
  rw [← hd,← he,hw]
  cases hh : f.parent v with
  | none => rfl
  | some u => simp only [hp u hh]

theorem signal_congr (ha : A v = B v) (hc : here i x y v)
    (hp : earlier A B i x y d v (radius n d+1+t)) (ht : t < radius n d + degree n a c) :
    signal (forest A i x d) (coinSeed i x) t v =
      signal (forest B i y d) (coinSeed i y) t v := by
  have he := labels_congr hp (by omega)
  have hd : (forest A i x d).depth v = (forest B i y d).depth v :=
    congrArg (· / n) (he v (Or.inl rfl))
  have hf : (forest A i x d).parent v = (forest B i y d).parent v := parent_congr ha he
  have hw : coinSeed i x v = coinSeed i y v := funext fun j => seed_owned _ _ (hc.2 j)
  cases t with
  | zero => exact speak_congr hd hf hw (fun _ _ => rfl)
  | succ t =>
    rw [signal,signal]
    apply speak_congr hd hf hw
    intro u hu
    have hadj : u ∈ A v := by
      change parent A _ v = some u at hu
      unfold parent at hu
      split at hu
      · contradiction
      · dsimp only at hu
        split at hu
        next hh =>
          obtain rfl := Option.some.inj hu
          exact (Finset.mem_filter.mp (Finset.min'_mem _ hh)).1
        · contradiction
    have h₁ := hp u (Or.inr hadj) (radius n d+1+t) (by omega)
    rw [signal_read _ _ _ _ _ (by omega),signal_read _ _ _ _ _ (by omega)] at h₁
    exact Option.map_injective (code_inj d) h₁

theorem prior_test (hp : earlier A B i x y d v (2*radius n d+degree n a c+1+(t+1)))
    (ht : t ≤ d) (u : Fin n) (hu : Near A v u) :
    Padding.Local.test A (forest A i x d).root t u =
      Padding.Local.test B (forest B i y d).root t u := by
  have hh := hp u hu (2*radius n d+degree n a c+1+t) (by omega)
  have he := congrArg (number (Alpha n m a c d C)) hh
  rw [tested _ _ _ _ _ _ ht,tested _ _ _ _ _ _ ht] at he
  change (if Padding.Local.test A (forest A i x d).root t u then 1 else 0) =
    (if Padding.Local.test B (forest B i y d).root t u then 1 else 0) at he
  cases h : Padding.Local.test A (forest A i x d).root t u <;>
    cases k : Padding.Local.test B (forest B i y d).root t u <;> simp_all only [ite_true,ite_false,
      Bool.false_eq_true, Nat.one_ne_zero,Nat.zero_ne_one]

/-- A vertex's single outgoing preprocessing word is a function of its
incident neighbor set, private words and strictly earlier local transcript. -/
theorem causal (ha : A v = B v) (hc : here i x y v)
    (hp : earlier A B i x y d v t) :
    layer A i x d v t = layer B i y d v t := by
  by_cases h₁ : t ≤ radius n d
  · have he : run A n (label (2*d+1) (Padding.Execution.decode x.1 i)) t v =
      run B n (label (2*d+1) (Padding.Execution.decode y.1 i)) t v := by
      cases t with
      | zero => exact Padding.Execution.owned _ _ _ _ hc.1
      | succ t =>
        rw [run,run]
        apply step_congr ha
        intro u hu
        have hh := hp u hu t (Nat.lt_succ_self _)
        have he := congrArg (number (Alpha n m a c d C)) hh
        rwa [label_read _ _ _ _ _ (by omega),label_read _ _ _ _ _ (by omega)] at he
    simp only [layer,ite_eq_left h₁]
    congr 2
    exact Fin.ext he
  by_cases h₂ : t < radius n d+1+(radius n d+degree n a c)
  · obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le (show radius n d+1 ≤ t by omega)
    rw [signal_read _ _ _ _ _ (by omega), signal_read _ _ _ _ _ (by omega),
      signal_congr ha hc hp (by omega)]
  by_cases h₃ : t < stride n a c d
  · obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le
      (show 2*radius n d+degree n a c+1 ≤ t by omega)
    have he (u : Fin n) (hu : Near A v u) :
        (forest A i x d).root u = (forest B i y d).root u :=
      congrArg identifier (labels_congr hp (by omega) u hu)
    have ht : Padding.Local.test A (forest A i x d).root r v =
        Padding.Local.test B (forest B i y d).root r v := by
      cases r with
      | zero => rfl
      | succ r => exact test_congr ha he (prior_test hp (by unfold stride at h₃;omega))
    simp only [layer,ite_eq_right h₁,ite_eq_right h₂,ite_eq_left h₃,Nat.add_sub_cancel_left]
    unfold forest at ht
    rw [ht]
  · simp only [layer,ite_eq_right h₁,ite_eq_right h₂,ite_eq_right h₃]

/-- Own earlier outputs can be removed from the hypothesis by induction. -/
theorem from_ports (ha : A v = B v) (hc : here i x y v)
    (hp : ∀ u ∈ A v, ∀ s, s < t → layer A i x d u s = layer B i y d u s) :
    layer A i x d v t = layer B i y d v t := by
  induction t using Nat.strong_induction_on with
  | h t ih =>
    apply causal ha hc
    intro u hu s hs
    rcases hu with rfl | hu
    · exact ih s hs (fun z hz r hr => hp z hz r (hr.trans hs))
    · exact hp u hu s hs

/-- A final clock can depend only on the processor's neighbor list, local
random words and packets received in the advertised preprocessing slots. -/
theorem physical_from_ports (ha : A v = B v) (hc : ∀ i, here i x y v)
    (hp : ∀ i, ∀ u ∈ A v, ∀ s, s < stride n a c d →
       layer A i x d u s = layer B i y d u s)
    (j : Fin m) (r : Nat) : physical A x d j v r = physical B y d j v r := by
  have hh : (fun i t => layer A i x d v t) = (fun i t => layer B i y d v t) := by
    funext i t
    by_cases ht : t < stride n a c d
    · exact from_ports ha (hc i) (fun u hu s hs => hp i u hu s (hs.trans ht))
    · have h₁ : ¬t ≤ radius n d := by unfold stride at ht;omega
      have h₂ : ¬t < radius n d+1+(radius n d+degree n a c) := by unfold stride at ht;omega
      simp only [layer,ite_eq_right h₁,ite_eq_right h₂,ite_eq_right ht]
  unfold physical
  rw [hh]

end RestorableShortestPaths.Schedule.Setup

