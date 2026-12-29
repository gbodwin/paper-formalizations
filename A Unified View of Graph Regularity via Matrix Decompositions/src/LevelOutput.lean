import LevelRecover
namespace GraphRegularity.Gate.Level
open Machine PositiveSelector NotesBridge SelectorRun
variable {n w s : ℕ}
def encode (C : Cut (Fin n)) :=
  row (((List.finRange n).map C.1) ++ ((List.finRange n).map C.2))
def masks (l : List (Cut (Fin n))) := l.flatMap encode

theorem same (P : Point n) : out (rawLevels P) (rawLevels P) = masks (PositiveSelector.cuts P) := by
  simp only [out,masks,PositiveSelector.cuts,List.flatMap_map,encode,Mask.bits,rawLevels,List.map_append,
    List.map_map,Function.comp_def]
def tail (P : Point n) :=
  ((List.finRange n) ×ˢ (List.finRange n)).map P.z
theorem order (P : Point n) :
    (coordinates n).map (LP.read P) = rawLevels P ++ tail P := by
  simp [coordinates,List.map_map,LP.read,rawLevels,tail,Function.comp_def]
def buffer (w : ℕ) (P : Point n) :=
  table w (0 :: (coordinates n).map (LP.read P))
theorem fits (P : Point n) (h : ∀ k, Cost.Bits s (LP.read P k:ℝ)) :
    Sized (s+1) (0 :: (rawLevels P ++ tail P)) := by
  rw [← order]
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx
  · exact fits_bits (by rw [Rat.cast_zero]; exact Cost.Bits.zero)
  obtain ⟨k,_,rfl⟩ := List.mem_map.mp hx
  exact fits_bits (h k)

def time (n s : ℕ) := cost (s+1) (2*n+n^2+1) (2*n)
theorem processed (P : Point n) (h : ∀ k, Cost.Bits s (LP.read P k:ℝ)) :
    let m := buffer (s+1) P
    Within step (time n s) (.copy m (2*n) 0 0) (.done m (2*n) (masks (PositiveSelector.cuts P))) := by
  intro m
  have u := recover (fits P h)
  dsimp only at u
  rw [same,← order,List.length_cons,List.length_map,(SelectorRun.dimensions n).1,
    show (rawLevels P).length = 2*n by simp [rawLevels,two_mul]] at u
  exact u
end GraphRegularity.Gate.Level
