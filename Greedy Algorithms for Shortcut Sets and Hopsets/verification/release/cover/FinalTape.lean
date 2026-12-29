import Crossings
namespace ShortcutRAM.Components
variable {G : Net} {V : List ℕ} {f : Labels} {p q : Book} {x y z i j : ℕ} {xs ys : List ℕ}
variable {c : Config} {m t : Mem} {es ds : List Edge} {n k a b l : ℕ} {rev : Bool}
open Cmd E
variable {M : Pic} {u : State} {h k' : ℕ}

def headerPic (M : Pic) :=
  {M with b13:=modifyAt (modifyAt (modifyAt M.b13 0 (M.b1 0)) 1 (M.b1 1)) 2 M.r8}

theorem finish_exact (U : pic m=M) (n0 : M.b1 0 ≤ c.n) (l0 : M.b1 1 ≤ c.n)
    (o : M.r8 ≤ 3*c.n) : pic (act c finish m)=headerPic M := by
  have a := small_word c (v:=M.b1 0) (by omega)
  have b := small_word c (v:=M.b1 1) (by omega)
  have g := small_word c (v:=M.r8) (by omega)
  wire [finish,U,headerPic,a,b,g]

theorem finish_written (hn : n≤c.n) (hl : l≤n) (cnt : ds.length ≤ 3*c.n)
    (src : Source n l es (pic m).b1) (out : Wrote (pic m) ds) :
    Source n l ds (pic (act c finish m)).b13 := by
  rw [finish_exact (M:=pic m) rfl (by rw [src.1];exact hn)
    (by rw [src.2.1];omega) (by rwa [out.1])]
  refine ⟨src.1,src.2.1,out.1,?_⟩
  intro i hi
  simp only [headerPic,modifyAt,ite_eq_right (by omega : ¬2=3+i),
    ite_eq_right (by omega : ¬1=3+i),ite_eq_right (by omega : ¬0=3+i)]
  exact out.2 i hi

theorem machine (ok : Valid n es) (hn : n≤c.n) (hl : l≤n)
    (d : Domain c (flatList es) es.length) (init : Ready n l es [] (pic m)) :
    ∃ ds, Valid n ds ∧ ds.length≤3*es.length ∧ Source n l ds (pic (act c program m)).b13 ∧
      Nonempty (Lines (Raw es) (Raw ds)) := by
  obtain ⟨p,P⟩ := both_trees d (build_exact ok hn d.arity init)
  have w := joins d P
  have lim := assembled_size (ds:=es) P.bounds le_rfl
  have eq : act c program m = act c finish (act c joinLines (act c trees (act c build m))) := by
    simp only [program,trees,seq_act]
  rw [eq]
  exact ⟨_,assembled_valid ok P.bounds P.all,lim,
    finish_written hn hl (lim.trans (Nat.mul_le_mul_left _ d.arity)) w.src w.out,P.proof⟩

theorem transform_bank (n l : ℕ) (a : Records) :
    rd (transform n l a).1 13 = (pic (act (config n a) program (loadInput n l a).1)).b13 := by
  simp only [transform,pic,act]

theorem adapter (ok : Valid n es) (hl : l≤n) :
    ∃ ds, Valid n ds ∧ ds.length≤3*es.length ∧
      Source n l ds (rd (transform n l es.toArray).1 13) ∧ Nonempty (Lines (Raw es) (Raw ds)) := by
  let c := config n es.toArray
  have dim : c.n=n+es.length := by simp [c,config]
  have d : Domain c (flatList es) es.length :=
    ⟨by omega,(flat_length es).le,fun _ ha => (ok.bound ha).trans_le (by omega)⟩
  rw [transform_bank]
  exact machine (c:=config n es.toArray) (m:=(loadInput n l es.toArray).1) ok (by change n≤c.n;omega) hl d (raw_ready ok hl)

end ShortcutRAM.Components
