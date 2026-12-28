import RestorableShortestPaths.NameExchange
import RestorableShortestPaths.CoreElection

/-! # From arbitrary external addresses to consecutive local names

Election, one-bit BFS, level exchange, parent acknowledgment, upward
counting, two downward passes, and a final neighbor-name exchange occupy
at most 24D+3 rounds in total. Each stage uses one word per directed port
per round. The graph, population, and neighbor list consumed by the
dense-ID algorithms are the images of the original network.
-/

namespace RestorableShortestPaths.Distributed.Preorder

open Local Discovery
variable {n D w H : Nat} {G : Graph (Fin n)} {P : Neighbors n} {ids : Fin n → Nat} {o : Fin n}

def rename {V W : Type*} (G : Graph V) (e : V ≃ W) : Graph W where
  adj x y := G.adj (e.symm x) (e.symm y)
  symm h := G.symm h
  loopless := G.loopless

def mapped {V W : Type*} (e : V ≃ W) (p : Route V) : Route W :=
  p.map (fun a => (e a.1,e a.2))

theorem walk_rename {V W : Type*} {G : Graph V} {s t : V} {p : Route V} (e : V ≃ W)
    (h : Walk G s t p) : Walk (rename G e) (e s) (e t) (mapped e p) := by
  induction h with
  | nil => exact .nil _
  | cons ha _ ih => exact .cons (by simpa only [rename,Equiv.symm_apply_apply] using ha) ih

def neighborImage (P : Neighbors n) (e : Fin n ≃ Fin n) : Neighbors n :=
  fun x => (P (e.symm x)).map e

theorem input_rename (hp : Input G P) (e : Fin n ≃ Fin n) : Input (rename G e) (neighborImage P e) := by
  intro x y
  change y ∈ (P (e.symm x)).map e ↔ G.adj (e.symm x) (e.symm y)
  rw [← hp (e.symm x) (e.symm y),List.mem_map]
  constructor
  · rintro ⟨z,hz,rfl⟩;simpa using hz
  · exact fun hy => ⟨e.symm y,hy,e.apply_symm_apply y⟩

theorem connected_rename (hc : Connected G) (e : Fin n ≃ Fin n) : Connected (rename G e) := by
  intro x y
  obtain ⟨p,h⟩ := hc (e.symm x) (e.symm y)
  exact ⟨_,by simpa only [Equiv.apply_symm_apply] using walk_rename e h⟩

theorem diameter_rename (hc : Connected G) (hd : Diameter G D) (e : Fin n ≃ Fin n) : Diameter (rename G e) D := by
  intro s x _
  obtain ⟨p,hp,hl⟩ := hd _ _ (hc (e.symm s) (e.symm x))
  exact ⟨mapped e p,by simpa only [Equiv.apply_symm_apply] using walk_rename e hp,by simpa [mapped] using hl⟩

theorem level_short (hp : Input G P) (hi : Function.Injective ids) (range : Within G o H) (v : Fin n) :
    level P ids (ids o) H v < n := by
  obtain ⟨p,hw,_⟩ := range v
  obtain ⟨q,hq⟩ := hw.reach.shortest
  rw [level_eq hp hi range hq]
  have h := (vertices o q).toFinset.card_le_univ
  rw [List.toFinset_card_of_nodup hq.simple] at h
  simpa [vertices] using h

def postElection (H : Nat) := H+1+1+H+H+H+1

theorem normalize (hp : Input G P) (hc : Connected G) (hd : Diameter G D) (hn : 2 ≤ n)
    (hi : Function.Injective ids) (hw : ∀ x, ids x < 2^w) (hw' : 0 < w) :
    ∃ i o, Elected G P ids D w i o ∧
      expense i + postElection (2^i) ≤ 24*D+3 ∧
      ∃ e : Fin n ≃ Fin n, Input (rename G e) (neighborImage P e) ∧ Connected (rename G e) ∧
        Diameter (rename G e) D ∧
        (∀ v, localNames P ids (flood P ids (2^i) v) (2^i) v =
          (n,(e v).val,((neighborImage P e (e v)).map Fin.val))) ∧
        (∀ v, (num (level P ids (ids o) (2^i) v)).length ≤ n.log2+2) ∧
        (∀ t v, (num (upward (children P (parentPort P (level P ids (ids o) (2^i)))) t v)).length ≤ n.log2+2) := by
  obtain ⟨i,o,he⟩ := elect hp hc hd hn hi hw hw'
  obtain ⟨e,h⟩ := names hp hi he.reached
  refine ⟨i,o,he,?_,e,input_rename hp e,connected_rename hc e,diameter_rename hc hd e,?_,?_,?_⟩
  · have := he.size
    have := he.rounds
    unfold postElection
    omega
  · intro v
    rw [he.chosen,h]
    simp [neighborImage,List.map_map]
  · exact fun v => word_bits (level_short hp hi he.reached v).le
  · intro t v
    rw [parentPort_eq]
    change (num (upward (build hp hi he.reached).kids t v)).length ≤ _
    rw [up_eq]
    exact word_bits (size_short ..)

end RestorableShortestPaths.Distributed.Preorder

