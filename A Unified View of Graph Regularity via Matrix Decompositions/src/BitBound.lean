import BitDevice
namespace GraphRegularity.Occ.Stack
open Tr
variable {n : ℕ}

def maxTags (n : ℕ) := n+2*n*n
def budget (n : ℕ) :=
  (1+n*(3*n+3)) + (1+(Tag.total n (maxTags n) +
    (1+((1+n*Tr.per (maxTags n) n)+(2*(n*(n+1))+2)))))

def encodePart (P : Part (Fin n)) := tape (code P).reverse

def finished (n : ℕ) (g ref out : Tape) :=
  Device.compact g ref ⟨.stop,[],[],1+n,0,out⟩

theorem padded (a b : ℕ) (h : a ≤ b) (s d : Device) (hf : cycle d = d)
    (he : cycle^[a] s = d) : cycle^[b] s = d := by
  rw [← Nat.sub_add_cancel h,Function.iterate_add_apply,he,Function.iterate_fixed hf]

theorem run (old extra : Tape) (fs : List (Attr (Fin n))) (h : fs ≠ [])
    (hinput : old ++ extra = packed fs (List.finRange n))
    (hold : old.length ≤ n*(n+1)) (hsize : fs.length ≤ maxTags n)
    (D : Fin n × Fin n → Bool)
    (he : ∀ p, D p = true ↔ signature fs p.1 = signature fs p.2) :
    ∃ g ref, cycle^[budget n] (.load old extra []) =
      finished n g ref (encodePart (partition D)) := by
  let sig := signature fs
  let g := packed fs []
  let ref := tape (Tag.encode sig)
  refine ⟨g,ref,?_⟩
  have a := initRun old extra
  rw [hinput] at a
  have e := Tr.execute fs h (List.finRange n) []
  rw [List.length_finRange,List.append_nil] at e
  obtain ⟨i,hi,r⟩ := simTr (Tr.ticks fs.length n) ⟨.next,packed fs (List.finRange n),[],[]⟩
  rw [e] at r
  have m := Tag.matrix sig fs.length (by simp [sig,signature])
  have d : Tag.matching sig = D := by
    funext p
    apply Bool.eq_iff_iff.mpr
    rw [he]
    exact decide_eq_true_iff
  rw [d] at m
  obtain ⟨j,hj,q⟩ := simTag g (Tag.total n fs.length) (Tag.beginOn ref.reverse)
  rw [m] at q
  have c := partitionRun D sig he
  have bi : i ≤ 1+n*Tr.per (maxTags n) n := by
    apply hi.trans
    apply (Tr.budget _ _).trans
    unfold per
    gcongr
  have bj : j ≤ Tag.total n (maxTags n) := by
    refine hj.trans ?_
    unfold Tag.total Tag.cost
    gcongr
  apply padded (Stack.ticks n 1 n + (1+(j+(1+(i+(2*old.length+2)))))) _ _ _ _ rfl
  · rw [Function.iterate_add_apply,Function.iterate_add_apply,Function.iterate_add_apply,
      Function.iterate_add_apply,Function.iterate_add_apply,a,r,Function.iterate_one]
    change cycle^[Stack.ticks n 1 n] (cycle (cycle^[j] (.compare g (Tag.beginOn ref.reverse)))) = _
    rw [q]
    change cycle^[Stack.ticks n 1 n] (.compact g ref (start (tape (inputRows D)))) = _
    rw [simStack,c.1]
    rfl
  · unfold Stack.budget
    have bt := c.2
    omega
end GraphRegularity.Occ.Stack
