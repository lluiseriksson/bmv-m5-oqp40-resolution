import BMVm5OQP40.Core

namespace BMVm5OQP40

abbrev Mon4 := Nat × Nat × Nat × Nat
abbrev Poly4 := List (Mon4 × Int)

def addMon4 (a b : Mon4) : Mon4 :=
  (a.1 + b.1, a.2.1 + b.2.1, a.2.2.1 + b.2.2.1, a.2.2.2 + b.2.2.2)

def swapYW (m : Mon4) : Mon4 := (m.1, m.2.2.2, m.2.2.1, m.2.1)
def rot1 (m : Mon4) : Mon4 := (m.2.1, m.2.2.1, m.2.2.2, m.1)
def rev4 (m : Mon4) : Mon4 := (m.2.2.2, m.2.2.1, m.2.1, m.1)

def d4Count (target m : Mon4) : Int :=
  let r0 := m; let r1 := rot1 r0; let r2 := rot1 r1; let r3 := rot1 r2
  let s0 := rev4 m; let s1 := rot1 s0; let s2 := rot1 s1; let s3 := rot1 s2
  (if r0 == target then 1 else 0) + (if r1 == target then 1 else 0) +
  (if r2 == target then 1 else 0) + (if r3 == target then 1 else 0) +
  (if s0 == target then 1 else 0) + (if s1 == target then 1 else 0) +
  (if s2 == target then 1 else 0) + (if s3 == target then 1 else 0)

def blockCoeffAt (G : List (List Int)) (wt : Poly4) (basis : List Poly4) (target : Mon4) : Int :=
  let R := basis.length
  sumInt R (fun i =>
    sumInt R (fun j =>
      let g := matAt G i j
      if decide (g = 0) then 0 else
        let bi := listAt [] basis i
        let bj := listAt [] basis j
        g * sumInt wt.length (fun kw =>
          let (mw, cw) := listAt ((0,0,0,0), 0) wt kw
          cw * sumInt bi.length (fun k1 =>
            let (m1, c1) := listAt ((0,0,0,0), 0) bi k1
            c1 * sumInt bj.length (fun k2 =>
              let (m2, c2) := listAt ((0,0,0,0), 0) bj k2
              let m := addMon4 mw (addMon4 m1 (swapYW m2))
              c2 * d4Count target m)))))

def psi4_G0 : List (List Int) := [
    [58, (-40 : Int), (-211 : Int), 45],
    [(-40 : Int), 96, 352, (-95 : Int)],
    [(-211 : Int), 352, 1888, (-468 : Int)],
    [45, (-95 : Int), (-468 : Int), 200]
  ]
def psi4_wt0 : Poly4 := [((1, 0, 0, 0), 1)]
def psi4_B0 : List Poly4 := [[((0, 2, 0, 0), (-2 : Int)), ((1, 1, 0, 0), 1), ((2, 0, 0, 0), 1)], [((0, 0, 2, 0), 1), ((0, 2, 0, 0), (-1 : Int))], [((0, 1, 1, 0), 1), ((0, 2, 0, 0), (-1 : Int))], [((0, 2, 0, 0), (-1 : Int)), ((1, 0, 1, 0), 1)]]
def psi4_G1 : List (List Int) := [
    [32]
  ]
def psi4_wt1 : Poly4 := [((3, 0, 0, 0), 1)]
def psi4_B1 : List Poly4 := [[((0, 0, 1, 0), (-2 : Int)), ((0, 1, 0, 0), 1), ((1, 0, 0, 0), 1)]]
def psi4_G2 : List (List Int) := [
    [32, 0],
    [0, 32]
  ]
def psi4_wt2 : Poly4 := [((2, 0, 1, 0), 1)]
def psi4_B2 : List Poly4 := [[((0, 1, 0, 0), (-1 : Int)), ((1, 0, 0, 0), 1)], [((0, 0, 1, 0), 1), ((0, 1, 0, 0), (-1 : Int))]]

def psi4CoeffAt (target : Mon4) : Int :=
  blockCoeffAt psi4_G0 psi4_wt0 psi4_B0 target +
  blockCoeffAt psi4_G1 psi4_wt1 psi4_B1 target +
  blockCoeffAt psi4_G2 psi4_wt2 psi4_B2 target

def psi4_D4_orbits : List (Mon4 × Int) := [((0, 0, 0, 5), 180), ((0, 0, 1, 4), 180), ((0, 0, 2, 3), 180), ((0, 1, 0, 4), 180), ((0, 1, 1, 3), 180), ((0, 1, 2, 2), 180), ((0, 1, 3, 1), 180), ((0, 2, 0, 3), 180), ((0, 2, 1, 2), 180), ((1, 1, 1, 2), (-2340 : Int))]

/-- Kernel-verified bit-exact polynomial identity 4 * K_4(x,y,z,w) = D4-SOS(Psi_4) across all 13 D4 orbits (all 56 deg-5 monomials)! -/
theorem psi4_exact_poly_identity :
    psi4_D4_orbits.all (fun (m, c) => decide (psi4CoeffAt m = c)) = true :=
  rfl

end BMVm5OQP40
