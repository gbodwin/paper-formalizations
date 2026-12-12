import LightEFTSpanners.CorrectedTableLayout

/-! Stored frame production. Each host record contains its actual
component index, used only to address the independent word source.
The index and both masks are compiled from the forest rows. -/
namespace LightEFTSpanners.Raw.Binary
open Fair Hosts StoredForestHosts
variable {n b w p m : ℕ} {J : Type}

def makeFrames (f : ℕ) (tables : List (J × Tables n)) :
    (l : List (Key n)) → TapeWords (Fin n) J m w l.length → List (Frame n) :=
  List.rec (motive := fun l => TapeWords (Fin n) J m w l.length → List (Frame n))
    (fun _ => [])
    (fun e _ tail x =>
      ⟨(ends e).1,(ends e).2,tables.map fun a => directVisit f e a.2 (x 0 a.1)⟩ ::
        tail (fun i => x i.succ))

theorem makeFrames_eq (f : ℕ) (js : List J) (data : J → Tables n)
    (l : List (Key n)) (x : TapeWords (Fin n) J m w l.length) :
    makeFrames f (js.map fun j => (j,data j)) l x = direct f js data l x := by
  induction l with
  | nil => rfl
  | cons e l ih =>
    let y : TapeWords (Fin n) J m w l.length := fun i => x i.succ
    change Frame.mk _ _ _ :: makeFrames f _ l y = Frame.mk _ _ _ :: direct f js data l y
    rw [ih,List.map_map]
    rfl

theorem compiled_frames (hb : 0 < b) (es : Forests n p)
    (f : ℕ) (l : List (Key n)) (hd : l.Nodup)
    (x : TapeWords (Fin n) (Index es) m w l.length) :
    let _ := finiteIndex es
    let _ := indexEq es
    makeFrames f (compileTables b es) l x =
      frames (indices es) (eligible es) (host es) ((decode (Index es) f m w l).value x) l := by
  let _ := finiteIndex es
  let _ := indexEq es
  dsimp only
  rw [compileTables_eq hb,makeFrames_eq]
  exact direct_spec (indices es) (eligible es) (host es) (tableModel es)
    (tableModel_incidence es) (fun _ => rfl) f l hd x

theorem labels_eq (hb : 0 < b) (es : Forests n p) :
    (compileTables b es).map Prod.fst = indices es := by
  rw [compileTables_eq hb,List.map_map]
  simp [Function.comp_def]

def frameSlots (n d j m : ℕ) :=
  1+d*(8+j*(6+m*(4+n*(2+n*8))))

def drawSlots (n d j m : ℕ) := scanSlots n d j m + frameSlots n d j m

def prepareWithTables (b f : ℕ) (es : Forests n p)
    (tables : List (Index es × Tables n)) (js : List (Index es)) (l : List (Key n))
    (x : TapeWords (Fin n) (Index es) m w l.length) :=
  let fee := arithmeticFee (Binary.width n b)
  let scan := scanTape f fee js x
  let cost := tableCharge es * fee + scan.2 + frameSlots n l.length js.length m * fee
  (scan.1,makeFrames f tables l x,cost)

def prepareTape (b f : ℕ) (es : Forests n p) (l : List (Key n))
    (x : TapeWords (Fin n) (Index es) m w l.length) :=
  let tables := compileTables b es
  prepareWithTables b f es tables (tables.map Prod.fst) l x

theorem prepareTape_spec (hb : 0 < b) (es : Forests n p)
    (f : ℕ) (l : List (Key n)) (hd : l.Nodup)
    (x : TapeWords (Fin n) (Index es) m w l.length) :
    let _ := finiteIndex es
    let _ := indexEq es
    let r := prepareTape b f es l x
    let d := decode (Index es) f m w l
    r.1 = d.ok x ∧ r.2.1 = frames (indices es) (eligible es) (host es) (d.value x) l ∧
    r.2.2 = (tableCharge es + drawSlots n l.length (indices es).length m)*
      arithmeticFee (Binary.width n b) := by
  let _ := finiteIndex es
  let _ := indexEq es
  have ha := scanTape_spec f (arithmeticFee (Binary.width n b)) (indices es) (indices_all es) l x
  simp only [prepareTape,prepareWithTables,labels_eq hb,ha.1,ha.2,compiled_frames hb es f l hd x,
    drawSlots,add_mul,add_assoc]
  exact ⟨trivial,trivial,trivial⟩

end LightEFTSpanners.Raw.Binary
