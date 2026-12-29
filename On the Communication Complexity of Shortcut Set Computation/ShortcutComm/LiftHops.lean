import ShortcutComm.LiftEdges
import ShortcutComm.Trace
import ShortcutComm.Chance

/-! Lemma 28. Condition on H′ first. Only the fixed prefix and suffix
of a path through a deleted vertex require random hits. -/

namespace ShortcutComm.Lift
open Bypass Connectors Initial Sampling Chance
noncomputable section

variable {V : Type} [DecidableEq V] {x y z : V} {G H T : Graph V} {D K : ℕ}
  {s : State V} {R : Finset V} {p : List V}

theorem expand (hs : Invariant G K s) {k : ℕ}
    (w : Walk (residual s G ⊔ H) x y k) :
    Walk (G ⊔ H) x y k ∨ Through (G ⊔ H) (removed s) x y := by
  have sub : residual s G ⊔ H ≤ Reach (G ⊔ H) :=
    sup_le (fun _ _ e => (hs.reach _ _ (.edge e)).mono le_sup_left)
      (fun _ _ e => .edge (.inr e))
  induction w with
  | nil => exact .inl (.nil _)
  | @cons x u y _ e t ih =>
    rcases ih with a | ⟨z,hz,h1,h2⟩
    · rcases e with e | e
      · rcases e.2.2 with f | f
        · exact .inl (.cons (.inl f) a)
        · obtain ⟨v,hv,hx,hu⟩ := hs.witness x u f
          have hn : s.net ≤ G ⊔ H := le_trans hs.real le_sup_left
          exact .inr ⟨v,hv,hx.mono hn,(hu.mono hn).trans a.reach⟩
      · exact .inl (.cons (.inr e) a)
    · exact .inr ⟨z,hz,(sub _ _ e).trans h1,h2⟩

theorem dichotomy (hs : Invariant G K s) (hv : Valid (residual s G) H D)
    (w : Reach G x y) : Within (G ⊔ H) D x y ∨ Through (G ⊔ H) (removed s) x y := by
  by_cases hx : x ∈ removed s
  · exact .inr ⟨x,hx,.refl _,w.mono le_sup_left⟩
  by_cases hy : y ∈ removed s
  · exact .inr ⟨y,hy,w.mono le_sup_left,.refl _⟩
  obtain ⟨k,hk,p⟩ := hv.2 x y (hs.keeps x y hx hy w)
  exact Or.imp (fun t => t.within hk) id (expand hs p)

def Front (G : Graph V) (D : ℕ) (x z : V) (R : Finset V) :=
  Within G (D/4) x z ∨ ∃ r ∈ R, Within G (D/4) x r ∧ Reach G r z

variable [Fintype V]

theorem front (hd : 8 ≤ D) (w : Reach G x z) (h : ℕ) :
    Bound (samples Finset.univ D h) (Front G D x z) 1 (2^h) := by
  obtain ⟨k,f,hf⟩ := w.shortest
  by_cases hk : k ≤ D/4
  · apply sure _ 1 (2^h)
    intro R _
    have a := hf.pref (le_refl k)
    rw [hf.finish] at a
    exact .inl (a.within hk)
  · have he := hf.window_card (a := 0) (b := D/4) (by omega)
    apply (hit Finset.univ (window f 0 (D/4)) (by omega : 0 < D) (Finset.subset_univ _)
      (by omega) h).mono
    rintro R _ ⟨r,hr,hm⟩
    obtain ⟨i,_,hi,rfl⟩ := mem_window.mp hm
    exact .inr ⟨f i,hr,(hf.pref (by omega)).within (by omega),(hf.suff (by omega)).reach⟩

def result (G H : Graph V) (s : State V) (T : Graph V) (R : Finset V) :=
  (G ⊔ H) ⊔ rel (extra s.paths T R)

theorem enter (hs : Invariant G K s) (ht : Data G s.paths T) (hh : H ≤ Reach G)
    (hp : p ∈ s.paths) (hz : z ∈ p) (hf : Front (G ⊔ H) D x z R) :
    ∃ a ∈ p, Within (result G H s T R) (D/4+1) x a ∧ Reach G a z := by
  rcases hf with w | ⟨r,hr,w,e⟩
  · exact ⟨z,hz,(w.mono le_sup_left).weaken (by omega),.refl _⟩
  · rw [Reach.lift_union hh] at e
    obtain ⟨a,ha,h1,h2⟩ := ht.covers hr hp (hs.paths p hp).1 hz e
    refine ⟨a,ha,(w.mono le_sup_left).append (h1.mono ?_),h2⟩
    rw [rel_extra]
    exact le_trans (le_trans le_sup_left le_sup_right) le_sup_right

theorem leave (hs : Invariant G K s) (ht : Data G s.paths T) (hh : H ≤ Reach G)
    (hp : p ∈ s.paths) (hz : z ∈ p) (hf : Front (rev (G ⊔ H)) D y z R) :
    ∃ b ∈ p, Within (result G H s T R) (D/4+1) b y ∧ Reach G z b := by
  rcases hf with w | ⟨r,hr,w,e⟩
  · exact ⟨z,hz,(w.reverse.mono le_sup_left).weaken (by omega),.refl _⟩
  · have er := e.reverse
    rw [rev_rev,Reach.lift_union hh] at er
    obtain ⟨b,hb,h1,h2⟩ := exit_covers ht hr hp (hs.paths p hp).1 hz er
    rw [Nat.add_comm (D/4)]
    refine ⟨b,hb,(h1.mono ?_).append (w.reverse.mono le_sup_left),h2⟩
    unfold result
    rw [rel_extra]
    exact le_trans (le_trans le_sup_right le_sup_right) le_sup_right

theorem pair (hg : DAG G) (hs : Invariant G K s) (ht : Data G s.paths T) (hd : 8 ≤ D)
    (hv : Valid (residual s G) H D) (h : ℕ) (x y : V) :
    Bound (samples Finset.univ D h)
      (fun R => Reach G x y → Within (result G H s T R) D x y) 2 (2^h) := by
  by_cases w : Reach G x y
  · rcases dichotomy hs hv w with a | ⟨z,hz,h1,h2⟩
    · exact sure (fun _ _ _ => a.mono le_sup_left) _ _
    · obtain ⟨p,hp,hz⟩ := Cover.mem_pathSet.mp hz
      have hh := le_trans hv.1 hs.reach
      apply ((front hd h1 h).and (front hd h2.reverse h)).mono
      rintro R _ ⟨hu,hw⟩ _
      obtain ⟨a,ha,wa,ea⟩ := enter hs ht hh hp hz hu
      obtain ⟨b,hb,wb,eb⟩ := leave hs ht hh hp hz hw
      have hh' : rel (H₀ s.paths) ≤ result G H s T R := by
        unfold result
        rw [rel_extra]
        exact le_trans le_sup_left le_sup_right
      have e := (two hg hs hp ha hb (ea.trans eb)).mono hh'
      exact ((wa.append e).append wb).weaken (by omega)
  · exact sure (fun _ _ a => (w a).elim) _ _

theorem valid (hg : DAG G) (hs : Invariant G K s) (ht : Data G s.paths T) (hd : 8 ≤ D)
    (hv : Valid (residual s G) H D) (h : ℕ) :
    Bound (samples Finset.univ D h)
      (fun R => Valid G (H ⊔ rel (extra s.paths T R)) D)
      (Fintype.card V * Fintype.card V * 2) (2^h) := by
  have h0 := forall_finite (fun q : V × V => fun R =>
    Reach G q.1 q.2 → Within (result G H s T R) D q.1 q.2)
    (fun q => pair hg hs ht hd hv h q.1 q.2)
  rw [Fintype.card_prod] at h0
  apply h0.mono
  intro R _ hw
  refine ⟨sup_le (le_trans hv.1 hs.reach) (fun _ _ e => (sound hg hs ht _ _ e).2),?_⟩
  rw [← sup_assoc]
  exact fun u v => hw (u,v)

end
end ShortcutComm.Lift
