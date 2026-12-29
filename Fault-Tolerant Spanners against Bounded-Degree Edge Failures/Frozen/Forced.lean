prelude
import Biclique
namespace Girth
open JointCover
variable {n f N k t d : Nat} {G : List (Edge n)} {H : List (Edge N)}
def Forced (G : List (Edge N)) (f t : Nat) :=
  ∀ H, FaultSpanner id G H f t → G ⊆ H

theorem Forced.mono {B : List (Edge N)} (h : Forced B d t) (hdf : d ≤ f) :
    Forced B f t := by
  intro H hp
  apply h
  exact ⟨hp.1,fun F hn hl => hp.2 F hn (fun v => Nat.le_trans (hl v) hdf)⟩

namespace Layout
variable (w : Layout n d N) {a : Edge N}

/-- Delete exactly the other edges in the biclique of a. -/
def faults (w : Layout n d N) (a : Edge N) :=
  avoid (w.block (w.parent a)) [a]

theorem legal (hs : Simple G) (ha : a ∈ w.blow G) :
    (w.faults a).Nodup ∧ w.faults a ⊆ w.blow G ∧
    a ∉ w.faults a ∧ ∀ v, load id (w.faults a) v ≤ d := by
  have he := (w.member ha).1
  refine ⟨(w.block_nd (w.parent a)).filter _,?_,?_,?_⟩
  · intro e hf
    exact List.mem_flatMap.mpr ⟨_,he,(avoid_iff.mp hf).1⟩
  · intro h
    exact (avoid_iff.mp h).2 List.mem_cons_self
  · intro v
    exact Nat.le_trans (filter_mass _ _ _) (w.degree (hs.noLoops _ he) v)

theorem project {b : Edge N} (hs : H ⊆ w.blow G)
    (miss : a ∉ H) (hb : b ∈ avoid H (w.faults a)) :
    w.parent b ∈ avoid G [w.parent a] := by
  obtain ⟨hh,hf⟩ := avoid_iff.mp hb
  obtain ⟨he,hb'⟩ := w.member (hs hh)
  refine avoid_iff.mpr ⟨he,?_⟩
  intro h
  rw [List.mem_singleton.mp h] at hb'
  apply hf
  exact avoid_iff.mpr ⟨hb',fun he' => miss (List.mem_singleton.mp he' ▸ hh)⟩

theorem missing_distance (hs : Simple G) (hg : Above G (2*k))
    (ha : a ∈ w.blow G) (sub : H ⊆ w.blow G) (miss : a ∉ H)
    (path : AtMost id (avoid H (w.faults a)) t a) : 2*k ≤ t := by
  obtain ⟨l,ht,hl,hh⟩ := path
  obtain ⟨b,hb,he⟩ := (read_walk w.orig ht (fun e he => w.project sub miss (hh e he))).1
  have h := detour hs hg (w.member ha).1 hb
  omega

theorem forced (hs : Simple G) (hg : Above G (2*k)) (ht : t < 2*k) :
    Forced (w.blow G) d t := by
  intro H hp a ha
  obtain ⟨hn,_,hf,hl⟩ := w.legal hs ha
  have h := hp.2 (w.faults a) hn hl a.1 a.2 1
    (single_edge (avoid_iff.mpr ⟨ha,hf⟩) (Nat.le_refl _))
  rw [Nat.one_mul] at h
  exact Classical.byContradiction (fun hno => Nat.not_le_of_lt ht
    (w.missing_distance hs hg ha (fun _ he => hp.1 _ he) hno h))
end Layout

/-- Finite statement with no asymptotic assumptions. In particular N=n*f
gives the graph in Section 7.1. -/
theorem finite_7_1 (hn : 0 < n) (hd : 0 < d) (hspace : n*d ≤ N)
    (hdf : d ≤ f) (hk : 0 < k) (hs : Simple G) (hg : Above G (2*k)) :
    ∃ B : List (Edge N), Simple B ∧ B.length = G.length*(d*d) ∧
      Forced B f (2*k-1) := by
  let w : Layout n d N := ⟨hn,hd,hspace⟩
  exact ⟨w.blow G,w.simple hs,w.count G,(w.forced hs hg (by omega : 2*k-1 < 2*k)).mono hdf⟩

theorem compulsory_size {B : List (Edge N)} (hb : Simple B)
    (hf : Forced B f t) (sp : FaultSpanner id B H f t) :
    B.length ≤ H.length ∧ (∀ e, e ∈ H ↔ e ∈ B) :=
  ⟨hb.distinct.length_le_of_subset (hf H sp),fun e => ⟨sp.1 e,fun h => hf H sp h⟩⟩
end Girth
