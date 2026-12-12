import BMVm5OQP40.Core

/-
  BMVm5OQP40/PolyRing.lean
  Purely structurally recursive (zero-axiom, `rfl`-reducible) sparse sorted-list polynomial
  arithmetic over Int using base-32 packed exponents (exact for all total degrees <= 20 < 32).
  Also constructs Delta_{n,4}(x^r), Delta_{n,5}(x^r), P_all, and cross weights directly inside Lean!
-/

namespace BMVm5OQP40

abbrev SPoly := List (Nat × Int)

/-- Tail-recursive list reverse-append (zero axioms!). -/
def revApp {α : Type} : List α → List α → List α
  | [], acc => acc
  | x :: xs, acc => revApp xs (x :: acc)

/-- Tail-recursive merge-add on fuel (zero `maxRecDepth` blowup, instant kernel `rfl`!). -/
def spAddTR : Nat → SPoly → SPoly → SPoly → SPoly
  | 0, p, _, acc => revApp acc p
  | _, [], q, acc => revApp acc q
  | _, p, [], acc => revApp acc p
  | fuel + 1, (k1, v1) :: t1, (k2, v2) :: t2, acc =>
    if k1 < k2 then spAddTR fuel t1 ((k2, v2) :: t2) ((k1, v1) :: acc)
    else if k2 < k1 then spAddTR fuel ((k1, v1) :: t1) t2 ((k2, v2) :: acc)
    else
      let s := v1 + v2
      if decide (s = 0) then spAddTR fuel t1 t2 acc else spAddTR fuel t1 t2 ((k1, s) :: acc)

def spAdd (p q : SPoly) : SPoly :=
  spAddTR (p.length + q.length + 1) p q []

def spSumPairs : List SPoly → List SPoly
  | [] => []
  | [p] => [p]
  | p :: q :: rest => spAdd p q :: spSumPairs rest

def spSumFuel : Nat → List SPoly → SPoly
  | _, [] => []
  | _, [p] => p
  | 0, ps => ps.foldl spAdd []
  | fuel + 1, ps => spSumFuel fuel (spSumPairs ps)

def spSum (ps : List SPoly) : SPoly :=
  spSumFuel 16 ps

def spMulTerm (k : Nat) (c : Int) (p : SPoly) : SPoly :=
  if decide (c = 0) then []
  else p.map (fun (k2, v2) => (k + k2, c * v2))

def spMul (p q : SPoly) : SPoly :=
  spSum (p.map (fun (k, c) => spMulTerm k c q))

def spFromPairs (xs : List (Nat × Int)) : SPoly :=
  spSum (xs.map (fun (k, c) => if decide (c = 0) then [] else [(k, c)]))

def rot4 (m : Nat) : Nat :=
  let a := m / 32768
  let rem := m % 32768
  rem * 32 + a

def rot5 (m : Nat) : Nat :=
  let a := m / 1048576
  let rem := m % 1048576
  rem * 32 + a

def spCyc4 (p : SPoly) : SPoly :=
  let p1 := spFromPairs (p.map (fun (m, c) => (rot4 m, c)))
  let p2 := spFromPairs (p.map (fun (m, c) => (rot4 (rot4 m), c)))
  let p3 := spFromPairs (p.map (fun (m, c) => (rot4 (rot4 (rot4 m)), c)))
  spAdd (spAdd p p1) (spAdd p2 p3)

def spCyc5 (p : SPoly) : SPoly :=
  let p1 := spFromPairs (p.map (fun (m, c) => (rot5 m, c)))
  let p2 := spFromPairs (p.map (fun (m, c) => (rot5 (rot5 m), c)))
  let p3 := spFromPairs (p.map (fun (m, c) => (rot5 (rot5 (rot5 m)), c)))
  let p4 := spFromPairs (p.map (fun (m, c) => (rot5 (rot5 (rot5 (rot5 m))), c)))
  spSum [p, p1, p2, p3, p4]

def spGramBlock (G : List (List Int)) (wt : SPoly) (bL bR : List SPoly) : SPoly :=
  let R := bL.length
  let pairPolys := (List.range R).flatMap (fun i =>
    let bi := listAt [] bL i
    (List.range R).map (fun j =>
      let g := matAt G i j
      if decide (g = 0) then []
      else
        let bj := listAt [] bR j
        spMulTerm 0 g (spMul bi bj)))
  spMul wt (spSum pairPolys)

def spEq : SPoly → SPoly → Bool
  | [], [] => true
  | (k1, v1) :: t1, (k2, v2) :: t2 =>
    decide (k1 = k2) && decide (v1 = v2) && spEq t1 t2
  | _, _ => false

/-- Base-32 unit monomials for 4 and 5 variables. -/
def pack4 (a b c d : Nat) : Nat := (((a * 32 + b) * 32 + c) * 32) + d
def pack5 (a b c d e : Nat) : Nat := ((((a * 32 + b) * 32 + c) * 32 + d) * 32) + e

def lin5 (i j : Nat) : SPoly :=
  let e : Nat → Nat := fun idx =>
    if idx == 0 then 1048576 else if idx == 1 then 32768
    else if idx == 2 then 1024 else if idx == 3 then 32 else 1
  spFromPairs [(e i, 1), (e j, 1)]

/-- Complete-graph K_5 denominator P_all = prod_{0 <= a < b <= 4} (x_a + x_b) constructed inside Lean! -/
def P_all_lean : SPoly :=
  spMul (spMul (spMul (lin5 0 1) (lin5 0 2)) (spMul (lin5 0 3) (lin5 0 4)))
        (spMul (spMul (spMul (lin5 1 2) (lin5 1 3)) (spMul (lin5 1 4) (lin5 2 3)))
               (spMul (lin5 2 4) (lin5 3 4)))

/-- Exact 4-variable symbol `scale * (h_n(x^r) - cnt * (xyzw)^(n*r/4))` constructed inside Lean! -/
def delta4_lean (n r cnt : Nat) (scale : Int) : SPoly :=
  let h_terms := (List.range (n + 1)).flatMap (fun a =>
    (List.range (n + 1 - a)).flatMap (fun b =>
      (List.range (n + 1 - a - b)).map (fun c =>
        let d := n - a - b - c
        (pack4 (a * r) (b * r) (c * r) (d * r), scale))))
  let pe := (n * r) / 4
  spAdd (spFromPairs h_terms) [(pack4 pe pe pe pe, -(scale * (cnt : Int)))]

/-- Exact 5-variable symbol `scale * (h_n(x^r) - cnt * (x1..x5)^(n*r/5))` constructed inside Lean! -/
def delta5_lean (n r cnt : Nat) (scale : Int) : SPoly :=
  let h_terms := (List.range (n + 1)).flatMap (fun a =>
    (List.range (n + 1 - a)).flatMap (fun b =>
      (List.range (n + 1 - a - b)).flatMap (fun c =>
        (List.range (n + 1 - a - b - c)).map (fun d =>
          let e := n - a - b - c - d
          (pack5 (a * r) (b * r) (c * r) (d * r) (e * r), scale)))))
  let pe := (n * r) / 5
  spAdd (spFromPairs h_terms) [(pack5 pe pe pe pe pe, -(scale * (cnt : Int)))]

/-- Exact cross weights W_{alpha, beta} constructed directly inside Lean! -/
def w13_24 : SPoly := spMul (lin5 0 2) (lin5 1 3)
def z_mon5 : SPoly := [(1, 1)]
def W5_odd (bi : Nat) : SPoly :=
  if bi == 0 then spMul (spMul z_mon5 w13_24) (spMul (lin5 0 3) (lin5 1 2))
  else if bi == 1 then spMul w13_24 (lin5 1 2)
  else if bi == 2 then spMul w13_24 (lin5 0 3)
  else spMul z_mon5 w13_24

def W5_even (bi : Nat) : SPoly :=
  if bi == 0 then spMul w13_24 (spMul (lin5 0 3) (lin5 1 2))
  else if bi == 1 then spMul (spMul z_mon5 w13_24) (lin5 1 2)
  else if bi == 2 then spMul (spMul z_mon5 w13_24) (lin5 0 3)
  else w13_24

end BMVm5OQP40
