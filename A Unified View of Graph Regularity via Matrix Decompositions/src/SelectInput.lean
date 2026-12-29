import SelectMachine
namespace GraphRegularity.Gate.Select
open Addr Machine PositiveSelector NotesBridge SelectorRun Cost
variable {n b s : ℕ} {A : QMat n} {d : Fin n → ℕ} {F : Pack.Port} {L : DenseOptimizer n}
def header (w : ℕ) (d : Fin n → ℕ) := table w (0::1::Addr.row (costsQ d))
def blank := each .i (.load ⋉ .save)
def blankTime (n w : ℕ) := eachTime n (readTime w 0+saveTime w (Rank.ops n)+1)
def blanks (n w : ℕ) := vcode w (fun _ : Fin n => 0)
theorem zeroRow (b : ℕ) (d : Fin n → ℕ) (u : Store) :
    let w := precision n b (W d)
    Runs blank (blankTime n w) (fresh n) ⟨header w d,[],u⟩ [] (fresh n)
      ⟨header w d,[],blanks n w ++ u⟩ [] := by
  intro w
  let e : Env := ⟨header w d,[],u⟩
  suffices t : Runs blank (blankTime n w) (fresh n) e [] (fresh n) (store e (blanks n w)) [] from t
  rw [blanks,vcode_eq]
  apply batch (r:=fresh n) (n:=n) .i rfl (by decide) rfl
  intro i t
  let r := put (fresh n) .i i.val
  have z : r .ptr = 0 := by simp [r,put,fresh]
  have q : Builds r (store e t) w .load (readTime w 0) (.lit 0) := by
    intro x
    have v := Addr.loadT r (store e t) x (w:=w) (i:=0) z (l:=0::1::Addr.row (costsQ d)) rfl (by simp)
    rw [show put r .ptr 0=r by rw [← z];exact Function.update_eq_self _ _] at v
    exact v
  exact commit (K:=Rank.ops n) (b:=b+W d) q
    (by change Bits _ ((0:ℚ):ℝ);rw [Rat.cast_zero];exact Bits.zero) (Nat.zero_le _)
def pad := blank ⋉ blank ⋉ blank ⋉ blank
def padTime (n w : ℕ) :=
  let k := blankTime n w
  k+(k+(k+k+1)+1)+1
def suffix (w : ℕ) (A : QMat n) :=
  let z := blanks n w
  z ++ (z ++ (z ++ (z ++ mcode w A)))
theorem layout (w : ℕ) (A : QMat n) (d : Fin n → ℕ) :
    Pack.mem A d w = header w d ++ suffix w A := by
  rw [Pack.mem,formatU]
  simp only [header,Rank.data,suffix,blanks,rest,vector,vcode,table,List.append_assoc,
    List.flatMap_cons,List.flatMap_nil,List.nil_append]
  rfl
theorem padT (b : ℕ) (A : QMat n) (d : Fin n → ℕ) :
    let w := precision n b (W d)
    Within Addr.step (padTime n w) (.go [pad] (fresh n) ⟨header w d,[],mcode w A⟩ [])
      (.go [] (fresh n) ⟨header w d,[],suffix w A⟩ []) := by
  intro w
  let z := blanks n w
  let u := mcode w A
  exact ((zeroRow b d u).seq ((zeroRow b d (z++u)).seq ((zeroRow b d (z++(z++u))).seq
    (zeroRow b d (z++(z++(z++u))))))) []
end GraphRegularity.Gate.Select
