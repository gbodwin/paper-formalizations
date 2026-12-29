import LocalError.Coordinates
import LocalError.Window

/-! L160–161. A consistent undirected shortest-path selector, independent
of the minimum-peak algorithms. A secondary additive cost records edge
multiplicities in binary. Its digits are bits on all shortest walks. -/
namespace LocalError.Network.Ties
open SimpleGraph Finset
variable {V : Type} [DecidableEq V] {N : Network V} {s t x y : V}

private def code (l : List (Sym2 V)) : List (Sym2 V) → ℕ
  | [] => 0
  | e :: R => l.count e + 2 * code l R

private theorem plus (p q R : List (Sym2 V)) :
    code (p ++ q) R = code p R + code q R := by
  induction R with
  | nil => simp [code]
  | cons e R ih => rw [code,code,code,List.count_append,ih]; omega

private theorem rev (p R : List (Sym2 V)) : code p.reverse R = code p R := by
  induction R with
  | nil => rfl
  | cons e R ih => simp [code,ih]

private theorem digits {p q : List (Sym2 V)} (hp : p.Nodup) (hq : q.Nodup)
    (R : List (Sym2 V)) (eq : code p R = code q R) :
    ∀ e ∈ R, p.count e = q.count e := by
  induction R with
  | nil => simp
  | cons e R ih =>
    have hp' := List.nodup_iff_count_le_one.mp hp e
    have hq' := List.nodup_iff_count_le_one.mp hq e
    simp only [code] at eq
    intro f hf
    rcases List.mem_cons.mp hf with rfl|h
    · omega
    exact ih (by omega) f h

private theorem same (p q : N.G.Walk s t) (hp : p.IsPath)
    (h : ∀ e, p.edges.count e = q.edges.count e) : p = q := by
  induction p with
  | @nil r =>
    cases q with
    | nil => rfl
    | @cons _ x _ a q =>
      have z := h s(r,x)
      simp at z
  | @cons s u t a p ih =>
    have hm : s(s,u) ∈ q.edges := by
      rw [← List.count_pos_iff,← h,List.count_pos_iff]
      simp
    cases q with
    | nil => simp at hm
    | @cons _ v _ b q =>
      have h' : s(s,v) ∈ (Walk.cons a p).edges := by
        rw [← List.count_pos_iff,h,List.count_pos_iff]
        simp
      have hv : v = u := by simpa only [Walk.snd_cons] using hp.eq_snd_of_mem_edges h'
      subst v
      have he : p = q := ih q hp.of_cons (by
        intro e
        have hh := h e
        simp only [Walk.edges_cons,List.count_cons] at hh
        omega)
      rw [he]

variable [Fintype V]

noncomputable def key (p : N.G.Walk s t) := code p.edges (univ : Finset (Sym2 V)).toList

def Chosen (p : N.G.Walk s t) : Prop :=
  N.Short p ∧ ∀ q : N.G.Walk s t, N.Short q → key p ≤ key q

theorem unique {p q : N.G.Walk s t} (h : Chosen p) (k : Chosen q) : p = q := by
  have eq := le_antisymm (h.2 q k.1) (k.2 p h.1)
  have hp : p.IsPath := Walk.bypass_eq_self_iff_isPath.mp (Walk.edges_injective h.1.reduced)
  exact same p q hp (fun e => digits h.1.distinct k.1.distinct _ eq e (by simp))

theorem consistent (w : N.G.Walk s t) : ∃! p : N.G.Walk s t, Chosen p := by
  classical
  obtain ⟨p,hp⟩ := short_exists w
  have ex : ∃ k : ℕ, ∃ q : N.G.Walk s t, N.Short q ∧ key q = k := ⟨_,p,hp,rfl⟩
  obtain ⟨q,hq,eq⟩ := Nat.find_spec ex
  have h : Chosen q := ⟨hq,fun r hr => eq.trans_le (Nat.find_min' ex ⟨r,hr,rfl⟩)⟩
  exact ⟨q,h,fun _ k => unique k h⟩

theorem reverse {p : N.G.Walk s t} (h : Chosen p) : Chosen p.reverse := by
  refine ⟨h.1.reverse,fun q hq => ?_⟩
  simpa only [key,Walk.edges_reverse,rev] using h.2 q.reverse hq.reverse

theorem subpath (l : N.G.Walk s x) (p : N.G.Walk x y) (r : N.G.Walk y t)
    (h : Chosen (l.append (p.append r))) : Chosen p := by
  have hp := Short.left p r (Short.right _ _ h.1)
  refine ⟨hp,fun q hq => ?_⟩
  have h' : N.Short (l.append (q.append r)) := by
    intro u
    apply le_trans _ (h.1 u)
    simp only [cost_append]
    exact add_le_add le_rfl (add_le_add (hq p) le_rfl)
  have hb := h.2 _ h'
  simp only [key,Walk.edges_append,plus] at hb ⊢
  omega

end LocalError.Network.Ties
