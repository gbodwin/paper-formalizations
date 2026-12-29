import GreedyShortcuts.KernelLift
import GreedyShortcuts.CanonicalSegments
import GreedyShortcuts.ShortcutWalk

/-! A sample may hit any shortest path for each exact-radius pair. The short
kernel only needs access and reachability, so those choices can be made
independently for different pairs. -/
namespace GreedyShortcuts.KernelDetours

open SimpleGraph DirectedPaths CanonicalSegments
open LinearDistancePreservers.ConsistentTiebreaking

variable {V W : Type*} [Fintype V] [DecidableEq V] [DecidableEq W]

def Via (G : V → V → Prop) (r : ℕ) (s t v : V) : Prop :=
  Reachable G s v ∧ Reachable G v t ∧ hopDist G s v + hopDist G v t = r

def Hits (G : V → V → Prop) (f : W ↪ V) (r : ℕ) : Prop :=
  ∀ s t, Reachable G s t → hopDist G s t = r → ∃ a : W, Via G r s t (f a)

def relation (G : V → V → Prop) (f : W ↪ V) (r : ℕ) (a b : W) : Prop :=
  Reachable G (f a) (f b) ∧ hopDist G (f a) (f b) ≤ r+1

theorem hop_of_optimal {G : V → V → Prop} {s t : V} {p : DWalk s t}
    (hp : Optimal G (fun _ _ => 1) p) : hopDist G s t = p.length := by
  let hr : Reachable G s t := ⟨p,hp.1⟩
  rw [hopDist_eq G hr, (canonical_optimal G s t hr).unique hp]

private theorem hop_triangle (G : V → V → Prop) {s v t : V}
    (hsv : Reachable G s v) (hvt : Reachable G v t) :
    hopDist G s t ≤ hopDist G s v + hopDist G v t := by
  let p := canonical G s v hsv
  let q := canonical G v t hvt
  have h := hopDist_le_walk G (p.append q) ((allowed_append G p q).mpr
    ⟨(canonical_optimal G s v hsv).1,(canonical_optimal G v t hvt).1⟩)
  simpa only [Walk.length_append, p, q, ← hopDist_eq] using h

theorem via_of_support {G : V → V → Prop} {s t v : V} {p : DWalk s t}
    (hp : Optimal G (fun _ _ => 1) p) (hv : v ∈ p.support) : Via G p.length s t v := by
  obtain ⟨i,hiv,hi⟩ := Walk.mem_support_iff_exists_getVert.mp hv
  subst v
  have hleft := hp.subwalk (p.isSubwalk_take i)
  have hright := hp.subwalk (p.isSubwalk_drop i)
  refine ⟨⟨p.take i,hleft.1⟩,⟨p.drop i,hright.1⟩,?_⟩
  rw [hop_of_optimal hleft, hop_of_optimal hright, Walk.take_length, Walk.drop_length]
  omega

variable [Fintype W]

theorem reachable_in_kernel {G : V → V → Prop} {f : W ↪ V} {r : ℕ} (hS : Hits G f r)
    {a b : W} (hab : Reachable G (f a) (f b)) : Reachable (relation G f r) a b := by
  suffices h : ∀ d a b, hopDist G (f a) (f b) = d → Reachable G (f a) (f b) →
      Reachable (relation G f r) a b from h _ a b rfl hab
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro a b hd hab
    by_cases hs : d ≤ r+1
    · exact reachable_edge ⟨hab, hd ▸ hs⟩
    · let p := canonical G (f a) (f b) hab
      have hp := canonical_optimal G (f a) (f b) hab
      have hpLen : p.length = d := (hopDist_eq G hab).symm.trans hd
      have hle : r+1 ≤ p.length := by omega
      let q := segment p 1 (r+1) (by omega)
      have hq := optimal_segment hp 1 (r+1) (by omega)
      have hqLen : q.length = r := by
        dsimp only [q]
        rw [segment_length p (by omega) hle]
        omega
      obtain ⟨c,hxc,hcy,hcost⟩ := hS _ _ ⟨q,hq.1⟩ ((hop_of_optimal hq).trans hqLen)
      have hstart := hp.subwalk (p.isSubwalk_take 1)
      have hend := hp.subwalk (p.isSubwalk_drop (r+1))
      have has : Reachable G (f a) (p.getVert 1) := ⟨p.take 1,hstart.1⟩
      have htb : Reachable G (p.getVert (r+1)) (f b) := ⟨p.drop (r+1),hend.1⟩
      have hac := hop_triangle G has hxc
      have hcb := hop_triangle G hcy htb
      rw [hop_of_optimal hstart, Walk.take_length] at hac
      rw [hop_of_optimal hend, Walk.drop_length, hpLen] at hcb
      exact reachable_trans (reachable_edge ⟨reachable_trans has hxc,by omega⟩)
        (ih _ (by omega) c b rfl (reachable_trans hcy htb))

def kernel {G : V → V → Prop} {f : W ↪ V} {r : ℕ} (hS : Hits G f r) :
    KernelLift.Kernel G W (2*r) (2*r+2) where
  embed := f
  injective := f.injective
  relation := relation G f r
  expand a b h := ⟨canonical G (f a) (f b) h.1,(canonical_optimal G _ _ h.1).1,
    by have hl := h.2; rw [← hopDist_eq G h.1]; omega⟩
  cover := by
    intro s t hst
    let p := canonical G s t hst
    have hp := canonical_optimal G s t hst
    by_cases hs : hopDist G s t ≤ 2*r
    · exact Or.inl hs
    · have hl : p.length = hopDist G s t := (hopDist_eq G hst).symm
      have hcut : r ≤ p.length-r := by omega
      have hleft := hp.subwalk (p.isSubwalk_take r)
      have hright := hp.subwalk (p.isSubwalk_drop (p.length-r))
      have hsi : Reachable G s (p.getVert r) := ⟨p.take r,hleft.1⟩
      have hjt : Reachable G (p.getVert (p.length-r)) t := ⟨p.drop (p.length-r),hright.1⟩
      have hsi' : hopDist G s (p.getVert r) = r := by
        rw [hop_of_optimal hleft, Walk.take_length]; omega
      have hjt' : hopDist G (p.getVert (p.length-r)) t = r := by
        rw [hop_of_optimal hright, Walk.drop_length]; omega
      obtain ⟨a,hsa,hai,hacost⟩ := hS _ _ hsi hsi'
      obtain ⟨b,hjb,hbt,hbcost⟩ := hS _ _ hjt hjt'
      have hij := ShortcutWalk.reachable_segment hp.1 hcut
      exact Or.inr ⟨a,b,hsa,by omega,
        reachable_in_kernel hS (reachable_trans hai (reachable_trans hij hjb)),hbt,by omega⟩

end GreedyShortcuts.KernelDetours
