import BMVm5OQP40.PolyRing

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

namespace BMVm5OQP40

/-- Raw polynomial quadratic form `sum_{i,j} G[i][j] * bL[i] * bR[j]` (before weight & cyclic sum). -/
def spGramRaw (G : List (List Int)) (bL bR : List SPoly) : SPoly :=
  let R := bL.length
  spSum ((List.range R).flatMap (fun i =>
    let bi := listAt [] bL i
    (List.range R).map (fun j =>
      let g := matAt G i j
      if decide (g = 0) then []
      else spMulTerm 0 g (spMul bi (listAt [] bR j)))))

/-- Filter a weighted polynomial `WQ` across all 5 cyclic rotations into residue bucket `rem (mod B)`. -/
def spCyc5Bucket (B rem : Nat) (WQ : SPoly) : SPoly :=
  let hits := WQ.flatMap (fun (m0, v) =>
    let m1 := rot5 m0
    let m2 := rot5 m1
    let m3 := rot5 m2
    let m4 := rot5 m3
    (if m0 % B == rem then [(m0, v)] else []) ++
    (if m1 % B == rem then [(m1, v)] else []) ++
    (if m2 % B == rem then [(m2, v)] else []) ++
    (if m3 % B == rem then [(m3, v)] else []) ++
    (if m4 % B == rem then [(m4, v)] else []))
  spFromPairs hits

/-- Partition an `SPoly` into `B` residue buckets `k % B = r`. -/
def spSplitBuckets (B : Nat) (p : SPoly) : List SPoly :=
  (List.range B).map (fun r => p.filter (fun (k, _) => k % B == r))

/-- Convolution-bucketed product: bucket `rem` of `p * q` = sum_{r1=0}^{B-1} p_b[r1] * q_b[(rem+B-r1)%B]! -/
def spMulBuckets (B rem : Nat) (pb qb : List SPoly) : SPoly :=
  spSum ((List.range B).map (fun r1 =>
    let r2 := (rem + B - r1) % B
    spMul (listAt [] pb r1) (listAt [] qb r2)))

/-- Canonical normal form of `P_all_lean` (291 terms), kernel-proved equal to `P_all_lean` once! -/
def P_all_lit : SPoly := [(34916, 1), (34947, 1), (35908, 1), (35939, 2), (35970, 1), (36931, 1), (36962, 1), (66660, 1), (66691, 1), (67652, 2), (67683, 4), (67714, 2), (68644, 1), (68675, 4), (68706, 4), (68737, 1), (69667, 1), (69698, 2), (69729, 1), (99396, 1), (99427, 2), (99458, 1), (100388, 1), (100419, 4), (100450, 4), (100481, 1), (101411, 2), (101442, 4), (101473, 2), (102434, 1), (102465, 1), (132163, 1), (132194, 1), (133155, 1), (133186, 2), (133217, 1), (134178, 1), (134209, 1), (1050724, 1), (1050755, 1), (1051716, 1), (1051747, 2), (1051778, 1), (1052739, 1), (1052770, 1), (1082468, 2), (1082499, 2), (1083460, 4), (1083491, 8), (1083522, 4), (1084452, 2), (1084483, 8), (1084514, 8), (1084545, 2), (1085475, 2), (1085506, 4), (1085537, 2), (1114212, 1), (1114243, 1), (1115204, 4), (1115235, 8), (1115266, 4), (1116196, 4), (1116227, 14), (1116258, 14), (1116289, 4), (1117188, 1), (1117219, 8), (1117250, 14), (1117281, 8), (1117312, 1), (1118211, 1), (1118242, 4), (1118273, 4), (1118304, 1), (1146948, 1), (1146979, 2), (1147010, 1), (1147940, 2), (1147971, 8), (1148002, 8), (1148033, 2), (1148932, 1), (1148963, 8), (1148994, 14), (1149025, 8), (1149056, 1), (1149955, 2), (1149986, 8), (1150017, 8), (1150048, 2), (1150978, 1), (1151009, 2), (1151040, 1), (1179715, 1), (1179746, 1), (1180707, 2), (1180738, 4), (1180769, 2), (1181699, 1), (1181730, 4), (1181761, 4), (1181792, 1), (1182722, 1), (1182753, 2), (1182784, 1), (2098276, 1), (2098307, 1), (2099268, 2), (2099299, 4), (2099330, 2), (2100260, 1), (2100291, 4), (2100322, 4), (2100353, 1), (2101283, 1), (2101314, 2), (2101345, 1), (2130020, 1), (2130051, 1), (2131012, 4), (2131043, 8), (2131074, 4), (2132004, 4), (2132035, 14), (2132066, 14), (2132097, 4), (2132996, 1), (2133027, 8), (2133058, 14), (2133089, 8), (2133120, 1), (2134019, 1), (2134050, 4), (2134081, 4), (2134112, 1), (2162756, 2), (2162787, 4), (2162818, 2), (2163748, 4), (2163779, 14), (2163810, 14), (2163841, 4), (2164740, 2), (2164771, 14), (2164802, 24), (2164833, 14), (2164864, 2), (2165763, 4), (2165794, 14), (2165825, 14), (2165856, 4), (2166786, 2), (2166817, 4), (2166848, 2), (2195492, 1), (2195523, 4), (2195554, 4), (2195585, 1), (2196484, 1), (2196515, 8), (2196546, 14), (2196577, 8), (2196608, 1), (2197507, 4), (2197538, 14), (2197569, 14), (2197600, 4), (2198530, 4), (2198561, 8), (2198592, 4), (2199553, 1), (2199584, 1), (2228259, 1), (2228290, 2), (2228321, 1), (2229251, 1), (2229282, 4), (2229313, 4), (2229344, 1), (2230274, 2), (2230305, 4), (2230336, 2), (2231297, 1), (2231328, 1), (3146820, 1), (3146851, 2), (3146882, 1), (3147812, 1), (3147843, 4), (3147874, 4), (3147905, 1), (3148835, 2), (3148866, 4), (3148897, 2), (3149858, 1), (3149889, 1), (3178564, 1), (3178595, 2), (3178626, 1), (3179556, 2), (3179587, 8), (3179618, 8), (3179649, 2), (3180548, 1), (3180579, 8), (3180610, 14), (3180641, 8), (3180672, 1), (3181571, 2), (3181602, 8), (3181633, 8), (3181664, 2), (3182594, 1), (3182625, 2), (3182656, 1), (3211300, 1), (3211331, 4), (3211362, 4), (3211393, 1), (3212292, 1), (3212323, 8), (3212354, 14), (3212385, 8), (3212416, 1), (3213315, 4), (3213346, 14), (3213377, 14), (3213408, 4), (3214338, 4), (3214369, 8), (3214400, 4), (3215361, 1), (3215392, 1), (3244067, 2), (3244098, 4), (3244129, 2), (3245059, 2), (3245090, 8), (3245121, 8), (3245152, 2), (3246082, 4), (3246113, 8), (3246144, 4), (3247105, 2), (3247136, 2), (3276834, 1), (3276865, 1), (3277826, 1), (3277857, 2), (3277888, 1), (3278849, 1), (3278880, 1), (4195395, 1), (4195426, 1), (4196387, 1), (4196418, 2), (4196449, 1), (4197410, 1), (4197441, 1), (4227139, 1), (4227170, 1), (4228131, 2), (4228162, 4), (4228193, 2), (4229123, 1), (4229154, 4), (4229185, 4), (4229216, 1), (4230146, 1), (4230177, 2), (4230208, 1), (4259875, 1), (4259906, 2), (4259937, 1), (4260867, 1), (4260898, 4), (4260929, 4), (4260960, 1), (4261890, 2), (4261921, 4), (4261952, 2), (4262913, 1), (4262944, 1), (4292642, 1), (4292673, 1), (4293634, 1), (4293665, 2), (4293696, 1), (4294657, 1), (4294688, 1)]

theorem P_all_verified : spEq P_all_lean P_all_lit = true := rfl

def P_all_b16 : List SPoly := spSplitBuckets 16 P_all_lit
def P_all_b32 : List SPoly := spSplitBuckets 32 P_all_lit


def spWtCyc5Bucket (B rem : Nat) (wt Q : SPoly) : SPoly :=
  let hits := Q.flatMap (fun (kq, vq) =>
    wt.flatMap (fun (kw, vw) =>
      let m0 := kq + kw
      let v  := vq * vw
      let m1 := rot5 m0
      let m2 := rot5 m1
      let m3 := rot5 m2
      let m4 := rot5 m3
      (if m0 % B == rem then [(m0, v)] else []) ++
      (if m1 % B == rem then [(m1, v)] else []) ++
      (if m2 % B == rem then [(m2, v)] else []) ++
      (if m3 % B == rem then [(m3, v)] else []) ++
      (if m4 % B == rem then [(m4, v)] else [])))
  spFromPairs hits


def P_all_b4 : List SPoly := spSplitBuckets 4 P_all_lit

/-- Split a list into 4 sublists by `(m / div) % 4` (single pass, tail-recursive!). -/
def splitMod4 (div : Nat) (xs : List (Nat × Int)) :
    List (Nat × Int) × List (Nat × Int) × List (Nat × Int) × List (Nat × Int) :=
  let rec go : List (Nat × Int) →
               List (Nat × Int) → List (Nat × Int) → List (Nat × Int) → List (Nat × Int) →
               List (Nat × Int) × List (Nat × Int) × List (Nat × Int) × List (Nat × Int)
    | [], a0, a1, a2, a3 => (a0, a1, a2, a3)
    | (m, v) :: rest, a0, a1, a2, a3 =>
      match (m / div) % 4 with
      | 0 => go rest ((m, v) :: a0) a1 a2 a3
      | 1 => go rest a0 ((m, v) :: a1) a2 a3
      | 2 => go rest a0 a1 ((m, v) :: a2) a3
      | _ => go rest a0 a1 a2 ((m, v) :: a3)
  go xs [] [] [] []

/-- Check all 16 residue buckets (mod 16) in ONE single pass over `WQ` (each sub-bucket has <= 180 terms!). -/
def checkAll16M5 (delta_b16 : List SPoly) (WQ0 WQ1 WQ2 WQ3 : SPoly) : Bool :=
  let WQ := spSum [WQ0, WQ1, WQ2, WQ3]
  -- Single-pass rotation + mod-4 split
  let rec goRot : SPoly →
                  List (Nat × Int) → List (Nat × Int) → List (Nat × Int) → List (Nat × Int) →
                  List (Nat × Int) × List (Nat × Int) × List (Nat × Int) × List (Nat × Int)
    | [], a0, a1, a2, a3 => (a0, a1, a2, a3)
    | (m0, v) :: rest, a0, a1, a2, a3 =>
      let push := fun (m : Nat) (b0 b1 b2 b3 : List (Nat × Int)) =>
        match m % 4 with
        | 0 => ((m, v) :: b0, b1, b2, b3)
        | 1 => (b0, (m, v) :: b1, b2, b3)
        | 2 => (b0, b1, (m, v) :: b2, b3)
        | _ => (b0, b1, b2, (m, v) :: b3)
      let m1 := rot5 m0; let m2 := rot5 m1; let m3 := rot5 m2; let m4 := rot5 m3
      let (b0, b1, b2, b3) := push m0 a0 a1 a2 a3
      let (b0, b1, b2, b3) := push m1 b0 b1 b2 b3
      let (b0, b1, b2, b3) := push m2 b0 b1 b2 b3
      let (b0, b1, b2, b3) := push m3 b0 b1 b2 b3
      let (b0, b1, b2, b3) := push m4 b0 b1 b2 b3
      goRot rest b0 b1 b2 b3
  let (q0, q1, q2, q3) := goRot WQ [] [] [] []
  let checkQ := fun (r0 : Nat) (ql : List (Nat × Int)) =>
    let (s0, s1, s2, s3) := splitMod4 4 ql
    spEq (spFromPairs s0) (spMulBuckets 16 (r0)      delta_b16 P_all_b16) &&
    spEq (spFromPairs s1) (spMulBuckets 16 (r0 + 4)  delta_b16 P_all_b16) &&
    spEq (spFromPairs s2) (spMulBuckets 16 (r0 + 8)  delta_b16 P_all_b16) &&
    spEq (spFromPairs s3) (spMulBuckets 16 (r0 + 12) delta_b16 P_all_b16)
  checkQ 0 q0 && checkQ 1 q1 && checkQ 2 q2 && checkQ 3 q3

end BMVm5OQP40
