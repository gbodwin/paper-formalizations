import PartialEFT.Cubic
namespace PartialEFT.Suzuki.Return

structure Weight where
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ
deriving BEq, DecidableEq

def plus (x y : Weight) : Weight := ⟨x.a+y.a,x.b+y.b,x.c+y.c,x.d+y.d⟩
def twistWeight (x : Weight) : Weight := ⟨2*x.b,x.a,2*x.d,x.c⟩

/-- Columns in Wilson basis order with the base flag first.
Exponents have a common offset (2,1,2,1), absorbed into the scalar. -/
def weights : List Weight := [
  ⟨3,1,2,1⟩ -- a-4
,
  ⟨2,1,3,1⟩ -- c-4
,
  ⟨1,2,2,1⟩ -- a-3
,
  ⟨1,1,2,2⟩ -- a-2
,
  ⟨3,0,4,0⟩ -- a-1
,
  ⟨2,1,2,1⟩ -- a0
,
  ⟨1,2,0,2⟩ -- a1
,
  ⟨3,1,2,0⟩ -- a2
,
  ⟨3,0,2,1⟩ -- a3
,
  ⟨1,1,2,1⟩ -- a4
,
  ⟨1,2,1,2⟩ -- b-4
,
  ⟨3,1,3,0⟩ -- b-3
,
  ⟨3,0,3,1⟩ -- b-2
,
  ⟨3,1,1,1⟩ -- b-1
,
  ⟨2,1,2,1⟩ -- b0
,
  ⟨1,1,3,1⟩ -- b1
,
  ⟨1,2,1,1⟩ -- b2
,
  ⟨1,1,1,2⟩ -- b3
,
  ⟨3,0,3,0⟩ -- b4
,
  ⟨2,2,1,1⟩ -- c-3
,
  ⟨2,1,1,2⟩ -- c-2
,
  ⟨0,2,1,2⟩ -- c-1
,
  ⟨4,0,3,0⟩ -- c1
,
  ⟨2,1,3,0⟩ -- c2
,
  ⟨2,0,3,1⟩ -- c3
,
  ⟨2,1,1,1⟩ -- c4
]

def weight (i : ℕ) := weights.getD i ⟨0,0,0,0⟩
def degree (t : ℕ) :=
  plus (plus (weight (first t)) (weight (second t))) (twistWeight (weight (third t)))

def rho : Op := fun j =>
  ([[0],
    [19],
    [2],
    [7],
    [6],
    [5],
    [4],
    [3],
    [8],
    [9],
    [11],
    [10],
    [13],
    [12],
    [14],
    [16],
    [15],
    [18],
    [17],
    [1],
    [22],
    [23],
    [20],
    [21],
    [25],
    [24]] : List Row).getD j []

def sigma : Op := fun j =>
  ([[1],
    [0],
    [20],
    [19],
    [22],
    [5],
    [21],
    [24],
    [23],
    [25],
    [10],
    [12],
    [11],
    [15],
    [5, 14],
    [13],
    [17],
    [16],
    [18],
    [3],
    [2],
    [6],
    [4],
    [8],
    [7],
    [9]] : List Row).getD j []

def long : Op := fun j =>
  ([[0, 1],
    [1],
    [2, 3],
    [3],
    [4],
    [5],
    [6, 21],
    [7, 8, 23, 24],
    [8, 24],
    [9],
    [10],
    [11, 12],
    [12],
    [5, 13, 15],
    [14, 15],
    [15],
    [16, 17],
    [17],
    [18],
    [2, 3, 19, 20],
    [3, 20],
    [21],
    [4, 22],
    [23, 24],
    [24],
    [9, 25]] : List Row).getD j []

def short : Op := fun j =>
  ([[0],
    [1, 10, 11, 19],
    [2],
    [3, 4, 6, 7],
    [4, 6, 14],
    [5, 6, 7],
    [6, 7],
    [7],
    [8],
    [9],
    [10, 11],
    [11, 19],
    [12, 13, 20, 22],
    [13],
    [14],
    [15, 16, 21, 23],
    [16],
    [17, 18],
    [18, 25],
    [19],
    [20, 22],
    [21, 23],
    [13, 22],
    [16, 23],
    [17, 18, 24, 25],
    [25]] : List Row).getD j []


structure Packet where
  row : Row
  deg : Weight
  r : Row
  s : Row
  l : Row
  t : Row

def emptyPacket : Packet := ⟨[],⟨0,0,0,0⟩,[],[],[],[]⟩

abbrev Book := ℕ → Packet
def page (B : Book) (j : ℕ) := (B (j%1024)).row
def agrees (B : Book) (r : Row) (M : Op) (ids : Row) : Bool :=
  mask (r.flatMap (pull M)) == mask (ids.flatMap (page B))

def test (B : Book) (i : ℕ) : Bool :=
  let p := B i
  p.row.all (fun j => decide (degree j = p.deg) && j != 1 && j != 703) &&
  agrees B p.row rho p.r && agrees B p.row sigma p.s &&
  agrees B p.row long p.l && agrees B p.row short p.t
end PartialEFT.Suzuki.Return
