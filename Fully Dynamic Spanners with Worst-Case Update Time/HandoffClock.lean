import HandoffDispatch
namespace DynamicSpanners.Regroup.Link
open Finset
variable {V : Type*} [LinearOrder V] [Fintype V]

def packet (K d : ℕ) (E : ℕ → Edge V) (i : ℕ) :=
  (dispatch K d (history K d E i) (E i)).2

def wire (K d : ℕ) (E : ℕ → Edge V) (t : ℕ) : Instr V :=
  (packet K d E (t/91))[t%91]?.getD (.inl (.idle (E (t/91))))

def tape (K d : ℕ) (E : ℕ → Edge V) (t : ℕ) :=
  through (fun j => [wire K d E j]) t

theorem length {K : ℕ} (hp : 0<K) (d : ℕ) (E : ℕ → Edge V) (i : ℕ) :
    (packet K d E i).length = 91 :=
  (dispatch_ok hp (history_ok hp d E i).1 (E i)).2.2.1

theorem partial_packet {K : ℕ} (hp : 0<K) (d : ℕ) (E : ℕ → Edge V)
    (i j : ℕ) (lt : j ≤ 91) :
    tape K d E (clock i + j) = tape K d E (clock i) ++ (packet K d E i).take j := by
  induction j with
  | zero => simp
  | succ j ih =>
    have b : j < (packet K d E i).length := by rw [length hp];omega
    have a : (clock i + j)/91=i := by unfold clock;omega
    have r : (clock i + j)%91=j := by unfold clock;omega
    have h : wire K d E (clock i+j) = (packet K d E i)[j] := by
      rw [wire,a,r,List.getElem?_eq_getElem b];rfl
    rw [←Nat.add_assoc]
    change tape K d E (clock i+j) ++ [wire K d E (clock i+j)] = _
    rw [ih (by omega),h,List.take_succ_eq_append_getElem b,List.append_assoc]

def state (K d : ℕ) (E : ℕ → Edge V) (t : ℕ) :=
  (tape K d E t).foldl drive (view K (start V))

theorem boundary {K : ℕ} (hp : 0<K) (d : ℕ) (E : ℕ → Edge V) (i : ℕ) :
    Proper K (view K (start V)) (tape K d E (clock i)) ∧
    state K d E (clock i) = view K (history K d E i) := by
  induction i with
  | zero => exact ⟨trivial,rfl⟩
  | succ i ih =>
    have c : clock (i+1)=clock i + 91 := by unfold clock;omega
    have m := dispatch_ok hp (history_ok hp d E i).1 (E i)
    have b := partial_packet hp d E i 91 le_rfl
    rw [List.take_of_length_le (length hp d E i).le] at b
    unfold state at *
    rw [c,b,join,List.foldl_append,ih.2]
    exact ⟨⟨ih.1,m.2.2.2.1⟩,m.2.2.2.2⟩

theorem permitted {K : ℕ} (hp : 0<K) (d : ℕ) (E : ℕ → Edge V) (t : ℕ) :
    allowed K (state K d E t) (wire K d E t) := by
  have good (u : ℕ) : Proper K (view K (start V)) (tape K d E u) := by
    let i := u/91
    let j := u%91
    have eq : clock i+j=u := by unfold clock i j;omega
    have a := partial_packet hp d E i j (by unfold j;omega)
    rw [eq] at a
    have b := (boundary hp d E i)
    have p : Proper K (view K (history K d E i)) (packet K d E i) :=
      (dispatch_ok hp (history_ok hp d E i).1 (E i)).2.2.2.1
    have q := (join K (view K (history K d E i)) ((packet K d E i).take j)
      ((packet K d E i).drop j)).mp (by rw [List.take_append_drop]; exact p)
    rw [a,join]
    exact ⟨b.1,by change Proper K (state K d E (clock i)) _;rw [b.2];exact q.1⟩
  have z := good (t+1)
  change Proper K (view K (start V)) (tape K d E t ++ [wire K d E t]) at z
  rw [join,Proper] at z
  exact z.2.1
end DynamicSpanners.Regroup.Link
