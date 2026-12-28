import RestorableShortestPaths.CoreWindowSearch

/-!
# Exact labels during the bounded search

Only the vertices needed by a short, sensitive job are required to have
their optimal parent available. Other vertices may send suboptimal labels.
All such labels stand for actual surviving walks, which suffices to prove
that they cannot displace the true answer at a covered target.
-/

namespace RestorableShortestPaths.Distributed.Truncated.Search

variable {n bits i j d H : Nat} {G : Graph (Fin n)} {w : Arc (Fin n) → Int}
  {π : Scheme (Fin n)} {A : Search n bits} {x y : Fin n}
  {good : Fin n → Prop} {a : Label n}

structure Sound (A : Search n bits) (G : Graph (Fin n)) (w : Arc (Fin n) → Int)
    (π : Scheme (Fin n)) : Prop where
  gen : Generated G w π
  incoming : Incoming G w A.net
  fits : Fits G w π bits
  start : ∀ {x a}, A.seed x = some a → Actual G w {A.source} x A.source a

structure Covered (A : Search n bits) (G : Graph (Fin n)) (w : Arc (Fin n) → Int)
    (π : Scheme (Fin n)) (good : Fin n → Prop) (H : Nat) : Prop where
  reach : ∀ {x}, good x → Reach G A.source x
  time : ∀ {x d}, good x → A.offset x = some d →
    d ≤ (π A.source x).length ∧ (π A.source x).length ≤ d + H
  parent : ∀ {x d}, good x → A.offset x = some d →
    A.seed x = some (label w (π A.source x)) ∨
      ∃ y, good y ∧ A.offset y = some d ∧ Link G π A.source y x

theorem Sound.pool_actual (h : Sound A G w π)
    {U : Cell n} (hu : ∀ {y b}, U y = some b → Actual G w {A.source} y A.source b)
    (ha : a ∈ pool (A.net x) (fun _ => U x) (A.sent j U) A.source) :
    Actual G w {A.source} x A.source a := by
  rcases pool_mem.mp ha with ha | ⟨y,d,hy,p,hp,_,rfl⟩
  · exact hu ha
  obtain ⟨he,rfl⟩ := (h.incoming _ _ _).mp hy
  obtain ⟨_,b,_,hb,_,hf,rfl⟩ := send_iff.mp hp
  obtain ⟨hs,q,hq,rfl⟩ := hu hb
  exact ⟨hs,_,hq.append (.single he),receive_fits hf⟩

theorem Sound.actual (h : Sound A G w π) (ha : A.run j x = some a) :
    Actual G w {A.source} x A.source a := by
  induction j generalizing x a with
  | zero => exact h.start ha
  | succ j ih =>
    rw [run,next] at ha
    split at ha
    · exact ih ha
    · exact h.pool_actual (fun hy => ih hy) (best_mem ha)

theorem Sound.keep (h : Sound A G w π) (ha : A.run i x = some (label w (π A.source x)))
    (hij : i ≤ j) : A.run j x = some (label w (π A.source x)) := by
  induction j, hij using Nat.le_induction with
  | base => exact ha
  | succ j _ ih =>
    rw [run,next]
    split
    · exact ih
    · exact best_exact h.gen (fun _ hn => h.pool_actual (fun hy => h.actual hy) hn)
        (pool_mem.mpr (.inl ih))

theorem Sound.send_exact (h : Sound A G w π)
    (hr : Reach G A.source x) (hd : A.offset x = some d)
    (hh : (π A.source x).length = d+i) (ha : A.run i x = some (label w (π A.source x))) :
    A.output i x = some (packet bits A.source (label w (π A.source x))) := by
  have hl := List.Nodup.length_le_card (h.gen.hit hr).shortest.simple
  simp only [vertices,List.length_append,List.length_map,List.length_cons,List.length_nil,
    Fintype.card_fin] at hl
  exact send_iff.mpr ⟨_,_,hd,ha,hh,⟨by simp only [label]; omega,h.fits hr⟩,rfl⟩

theorem Sound.advance (h : Sound A G w π) (hy : Link G π A.source y x)
    (hd : A.offset x = some d) (hh : (π A.source x).length = d+(i+1))
    (hs : A.output i y = some (packet bits A.source (label w (π A.source y)))) :
    A.run (i+1) x = some (label w (π A.source x)) := by
  rw [run,next]
  split
  · rename_i he
    rw [hd] at he
    cases ha : A.run i x with
    | none => simp [ha,freeze] at he
    | some a =>
      obtain ⟨_,p,hp,rfl⟩ := h.actual ha
      have hl := (h.gen.hit hy.target).shortest.min _ hp
      simp [ha,freeze,label] at he
      omega
  · apply best_exact h.gen (fun _ hn => h.pool_actual (fun ha => h.actual ha) hn)
    apply pool_mem.mpr
    refine .inr ⟨y,w (y,x),(h.incoming _ _ _).mpr ⟨hy.edge,rfl⟩,_,hs,rfl,?_⟩
    rw [receive_eq h.gen h.fits hy.reach,hy.path]

theorem Covered.on_time (h : Covered A G w π good H) (hs : Sound A G w π)
    (hx : good x) (hd : A.offset x = some d) (hh : (π A.source x).length = d+i) :
    A.run i x = some (label w (π A.source x)) := by
  induction i generalizing x with
  | zero =>
    rcases h.parent hx hd with h | ⟨y,hy,hd',hp⟩
    · exact h
    obtain ⟨hl,_⟩ := h.time hy hd'
    simp [hp.path] at hh
    omega
  | succ i ih =>
    rcases h.parent hx hd with ha | ⟨y,hy,hd',hp⟩
    · exact hs.keep (i := 0) ha (Nat.zero_le _)
    have ht : (π A.source y).length = d+i := by
      simp [hp.path] at hh
      omega
    exact hs.advance hp hd hh (hs.send_exact hp.reach hd' ht (ih hy hd' ht))

theorem Covered.exact (h : Covered A G w π good H) (hs : Sound A G w π)
    (hx : good x) (hd : A.offset x = some d) :
    A.run H x = some (label w (π A.source x)) := by
  obtain ⟨hl,hu⟩ := h.time hx hd
  apply hs.keep (i := (π A.source x).length - d) _ (by omega)
  exact h.on_time hs hx hd (by omega)

end RestorableShortestPaths.Distributed.Truncated.Search
