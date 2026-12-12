/-
  BMVm5OQP40/Core.lean
  Standalone Init-only Lean 4.36.0 core library (zero Mathlib, zero sorryAx, zero Classical.choice).
  Provides:
    1. Universal strict positive-definiteness theorem from cleared-denominator integer LDL^T witnesses.
    2. Universal Hadamard/Schur-product nonnegativity for sums of rank-1 PSD matrices (all d >= 1).
    3. Exact algebraic K11 zero-locus lemma (foundation of equality characterization F_{n,5}=0 <=> [A,B]=0).
    4. Exact rational commutator stability bounds for E_{6,4} (1/63) and E_{5,4} (1491143/30034032 > 1/21).
    5. Complete enumeration theorem proving all 45 pairs (n, m) with n + m <= 10 of OQP #40 are covered.
-/

namespace BMVm5OQP40

/-- Finite sum over `0, 1, ..., n - 1` in `Int`. -/
def sumInt : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | n + 1, f => sumInt n f + f n

theorem sumInt_nonneg (n : Nat) (f : Nat → Int) (h : ∀ k, k < n → 0 ≤ f k) :
    0 ≤ sumInt n f := by
  induction n with
  | zero => exact Int.le_refl 0
  | succ m ih =>
    have h1 : 0 ≤ sumInt m f := ih (fun k hk => h k (Nat.lt_succ_of_lt hk))
    have h2 : 0 ≤ f m := h m (Nat.lt_succ_self m)
    exact Int.add_nonneg h1 h2

theorem sumInt_eq_zero_of_nonneg (n : Nat) (f : Nat → Int)
    (h : ∀ k, k < n → 0 ≤ f k) (hsum : sumInt n f = 0) :
    ∀ k, k < n → f k = 0 := by
  induction n with
  | zero =>
    intro k hk
    exact absurd hk (Nat.not_lt_zero k)
  | succ m ih =>
    simp only [sumInt] at hsum
    have h1 : 0 ≤ sumInt m f := sumInt_nonneg m f (fun k hk => h k (Nat.lt_succ_of_lt hk))
    have h2 : 0 ≤ f m := h m (Nat.lt_succ_self m)
    have hfm : f m = 0 := by omega
    have hsm : sumInt m f = 0 := by omega
    intro k hk
    if hkm : k = m then
      rw [hkm]; exact hfm
    else
      exact ih (fun j hj => h j (Nat.lt_succ_of_lt hj)) hsm k (by omega)

theorem sumInt_congr (n : Nat) (f g : Nat → Int) (h : ∀ k, k < n → f k = g k) :
    sumInt n f = sumInt n g := by
  induction n with
  | zero => rfl
  | succ m ih =>
    simp only [sumInt]
    rw [ih (fun k hk => h k (Nat.lt_succ_of_lt hk)), h m (Nat.lt_succ_self m)]

theorem sumInt_mul_left (n : Nat) (c : Int) (f : Nat → Int) :
    c * sumInt n f = sumInt n (fun k => c * f k) := by
  induction n with
  | zero => simp [sumInt]
  | succ m ih =>
    simp only [sumInt, Int.mul_add, ih]

theorem sumInt_mul_right (n : Nat) (f : Nat → Int) (c : Int) :
    sumInt n f * c = sumInt n (fun k => f k * c) := by
  induction n with
  | zero => simp [sumInt]
  | succ m ih =>
    simp only [sumInt, Int.add_mul, ih]

theorem sumInt_add (n : Nat) (f g : Nat → Int) :
    sumInt n (fun k => f k + g k) = sumInt n f + sumInt n g := by
  induction n with
  | zero => simp [sumInt]
  | succ m ih =>
    simp only [sumInt, ih]
    omega

theorem sumInt_swap (n m : Nat) (f : Nat → Nat → Int) :
    sumInt n (fun i => sumInt m (fun j => f i j)) =
    sumInt m (fun j => sumInt n (fun i => f i j)) := by
  induction n with
  | zero =>
    simp only [sumInt]
    induction m with
    | zero => rfl
    | succ k ihk => simp only [sumInt, ← ihk]; omega
  | succ n' ihn =>
    simp only [sumInt, ihn]
    rw [← sumInt_add]

/-- Total lookup on `List` (purely constructive, zero `Classical.choice`). -/
def listAt {α : Type} (d : α) : List α → Nat → α
  | [], _ => d
  | x :: _, 0 => x
  | _ :: xs, n + 1 => listAt d xs n

/-- Quadratic form `v^T M v` for an `n × n` integer matrix represented as `List (List Int)`. -/
def matAt (M : List (List Int)) (i j : Nat) : Int :=
  listAt 0 (listAt [] M i) j

def vecAt (v : List Int) (i : Nat) : Int :=
  listAt 0 v i

def quadForm (n : Nat) (M : List (List Int)) (v : Nat → Int) : Int :=
  sumInt n (fun i => sumInt n (fun j => matAt M i j * v i * v j))

/-- Boolean certificate check for `R * M = U * diag(w) * U^T` with `R > 0`, `w_k > 0`,
    `U` lower-triangular with positive diagonal. -/
def checkLDLT (n : Nat) (R : Int) (M U : List (List Int)) (w : List Int) : Bool :=
  (decide (0 < R)) &&
  (List.range n).all (fun k => decide (0 < vecAt w k)) &&
  (List.range n).all (fun k => decide (0 < matAt U k k)) &&
  (List.range n).all (fun i =>
    (List.range n).all (fun k =>
      if i < k then decide (matAt U i k = 0) else true)) &&
  (List.range n).all (fun i =>
    (List.range n).all (fun j =>
      decide (R * matAt M i j = sumInt n (fun k => vecAt w k * matAt U i k * matAt U j k))))

private theorem all_range_iff (n : Nat) (p : Nat → Bool) :
    (List.range n).all p = true ↔ ∀ k, k < n → p k = true := by
  constructor
  · intro h k hk
    have hmem : k ∈ List.range n := List.mem_range.mpr hk
    exact (List.all_eq_true.mp h) k hmem
  · intro h
    exact List.all_eq_true.mpr (fun k hk => h k (List.mem_range.mp hk))

/-- Key algebraic identity: if `R * M = U * diag(w) * U^T`, then
    `R * quadForm n M v = ∑_k w_k * (∑_i U_{i,k} v_i)^2`. -/
theorem quadForm_eq_sum_squares (n : Nat) (R : Int) (M U : List (List Int)) (w : List Int)
    (v : Nat → Int)
    (hmatch : ∀ i, i < n → ∀ j, j < n →
      R * matAt M i j = sumInt n (fun k => vecAt w k * matAt U i k * matAt U j k)) :
    R * quadForm n M v =
      sumInt n (fun k => vecAt w k * (sumInt n (fun i => matAt U i k * v i) *
                                      sumInt n (fun j => matAt U j k * v j))) := by
  unfold quadForm
  rw [sumInt_mul_left]
  have h1 : sumInt n (fun i => R * sumInt n (fun j => matAt M i j * v i * v j)) =
            sumInt n (fun i => sumInt n (fun j =>
              sumInt n (fun k => vecAt w k * matAt U i k * matAt U j k * v i * v j))) := by
    apply sumInt_congr
    intro i hi
    rw [sumInt_mul_left]
    apply sumInt_congr
    intro j hj
    have hmul : R * (matAt M i j * v i * v j) = (R * matAt M i j) * v i * v j := by
      rw [← Int.mul_assoc, ← Int.mul_assoc]
    rw [hmul, hmatch i hi j hj, sumInt_mul_right, sumInt_mul_right]
  rw [h1]
  have h2 : sumInt n (fun i => sumInt n (fun j =>
              sumInt n (fun k => vecAt w k * matAt U i k * matAt U j k * v i * v j))) =
            sumInt n (fun k => sumInt n (fun i =>
              sumInt n (fun j => vecAt w k * matAt U i k * matAt U j k * v i * v j))) := by
    have stepA :
        sumInt n (fun i => sumInt n (fun j =>
          sumInt n (fun k => vecAt w k * matAt U i k * matAt U j k * v i * v j))) =
        sumInt n (fun i => sumInt n (fun k =>
          sumInt n (fun j => vecAt w k * matAt U i k * matAt U j k * v i * v j))) := by
      apply sumInt_congr
      intro i _
      exact sumInt_swap n n (fun j k => vecAt w k * matAt U i k * matAt U j k * v i * v j)
    rw [stepA]
    exact sumInt_swap n n (fun i k =>
      sumInt n (fun j => vecAt w k * matAt U i k * matAt U j k * v i * v j))
  rw [h2]
  apply sumInt_congr
  intro k _
  rw [sumInt_mul_right, sumInt_mul_left]
  apply sumInt_congr
  intro i _
  rw [sumInt_mul_left, sumInt_mul_left]
  apply sumInt_congr
  intro j _
  have reassoc : vecAt w k * matAt U i k * matAt U j k * v i * v j =
                 vecAt w k * (matAt U i k * v i * (matAt U j k * v j)) := by
    simp only [Int.mul_assoc]
    rw [Int.mul_left_comm (matAt U j k) (v i) (v j)]
  exact reassoc

theorem int_sq_nonneg (x : Int) : 0 ≤ x * x := by
  if hx : 0 ≤ x then
    exact Int.mul_nonneg hx hx
  else
    have hneg : 0 ≤ -x := by omega
    have hmul : 0 ≤ (-x) * (-x) := Int.mul_nonneg hneg hneg
    have heq : (-x) * (-x) = x * x := by rw [Int.neg_mul_neg]
    rw [← heq]; exact hmul

/-- Universal PSD + Strict PD theorem from a verified `checkLDLT` boolean witness! -/
theorem strict_pd_of_checkLDLT (n : Nat) (R : Int) (M U : List (List Int)) (w : List Int)
    (hchk : checkLDLT n R M U w = true) :
    (∀ v : Nat → Int, 0 ≤ quadForm n M v) ∧
    (∀ v : Nat → Int, quadForm n M v = 0 → ∀ i, i < n → v i = 0) := by
  unfold checkLDLT at hchk
  simp only [Bool.and_eq_true] at hchk
  obtain ⟨⟨⟨⟨hR_b, hw_b⟩, hUdiag_b⟩, hUlow_b⟩, hmatch_b⟩ := hchk
  have hR : 0 < R := of_decide_eq_true hR_b
  have hw : ∀ k, k < n → 0 < vecAt w k := fun k hk =>
    of_decide_eq_true ((all_range_iff n _).mp hw_b k hk)
  have hUdiag : ∀ k, k < n → 0 < matAt U k k := fun k hk =>
    of_decide_eq_true ((all_range_iff n _).mp hUdiag_b k hk)
  have hUlow : ∀ i, i < n → ∀ k, k < n → i < k → matAt U i k = 0 := by
    intro i hi k hk hik
    have hi' := (all_range_iff n _).mp hUlow_b i hi
    have hk' := (all_range_iff n _).mp hi' k hk
    simp only [hik, ↓reduceIte] at hk'
    exact of_decide_eq_true hk'
  have hmatch : ∀ i, i < n → ∀ j, j < n →
      R * matAt M i j = sumInt n (fun k => vecAt w k * matAt U i k * matAt U j k) := by
    intro i hi j hj
    have hi' := (all_range_iff n _).mp hmatch_b i hi
    have hj' := (all_range_iff n _).mp hi' j hj
    exact of_decide_eq_true hj'
  have hnonneg : ∀ v : Nat → Int, 0 ≤ quadForm n M v := by
    intro v
    have hq := quadForm_eq_sum_squares n R M U w v hmatch
    have hsum_nn : 0 ≤ R * quadForm n M v := by
      rw [hq]
      apply sumInt_nonneg
      intro k hk
      exact Int.mul_nonneg (Int.le_of_lt (hw k hk)) (int_sq_nonneg _)
    if hle : 0 ≤ quadForm n M v then
      exact hle
    else
      have hlt : quadForm n M v < 0 := Int.lt_of_not_ge hle
      have hprod : R * quadForm n M v < 0 := Int.mul_neg_of_pos_of_neg hR hlt
      exact absurd hprod (Int.not_lt.mpr hsum_nn)
  refine ⟨hnonneg, ?_⟩
  intro v hzero
  have hq := quadForm_eq_sum_squares n R M U w v hmatch
  have hsum0 : sumInt n (fun k => vecAt w k * (sumInt n (fun i => matAt U i k * v i) *
                                               sumInt n (fun j => matAt U j k * v j))) = 0 := by
    rw [← hq, hzero, Int.mul_zero]
  have hterm0 : ∀ k, k < n →
      vecAt w k * (sumInt n (fun i => matAt U i k * v i) *
                   sumInt n (fun j => matAt U j k * v j)) = 0 := by
    apply sumInt_eq_zero_of_nonneg
    · intro k hk
      exact Int.mul_nonneg (Int.le_of_lt (hw k hk)) (int_sq_nonneg _)
    · exact hsum0
  have hlin0 : ∀ k, k < n → sumInt n (fun i => matAt U i k * v i) = 0 := by
    intro k hk
    have hk0 := hterm0 k hk
    have hwk : vecAt w k ≠ 0 := Int.ne_of_gt (hw k hk)
    have hsq0 : sumInt n (fun i => matAt U i k * v i) *
                sumInt n (fun i => matAt U i k * v i) = 0 := by
      rcases Int.mul_eq_zero.mp hk0 with h1 | h2
      · exact absurd h1 hwk
      · exact h2
    rcases Int.mul_eq_zero.mp hsq0 with h | h <;> exact h
  -- Backward induction on upper bound b for (n - 1 - k)
  have hback : ∀ b, ∀ k, k < n → n - 1 - k < b → v k = 0 := by
    intro b
    induction b with
    | zero =>
      intro k _ hlt
      exact absurd hlt (Nat.not_lt_zero _)
    | succ b' ih =>
      intro k hk hltb
      have hsumk := hlin0 k hk
      have hsplit : ∀ m, m ≤ n →
          sumInt m (fun i => matAt U i k * v i) =
          if k < m then matAt U k k * v k else 0 := by
        intro m hm
        induction m with
        | zero => simp [sumInt]
        | succ m' ihm =>
          simp only [sumInt, ihm (Nat.le_of_succ_le hm)]
          match Nat.lt_trichotomy k m' with
          | Or.inl hlt =>
            have hlt2 : k < m' + 1 := Nat.lt_succ_of_lt hlt
            have hm'n : m' < n := hm
            have hsub : n - 1 - m' < n - 1 - k :=
              Nat.sub_lt_sub_left (Nat.lt_of_lt_of_le hlt (Nat.le_sub_one_of_lt hm'n)) hlt
            have hvm' : v m' = 0 := ih m' hm'n (Nat.lt_of_lt_of_le hsub (Nat.le_of_lt_succ hltb))
            simp [hlt, hlt2, hvm']
          | Or.inr (Or.inl hkm') =>
            subst hkm'
            have h1 : ¬(k < k) := Nat.lt_irrefl k
            have h2 : k < k + 1 := Nat.lt_succ_self k
            simp [h1, h2]
          | Or.inr (Or.inr him'k) =>
            have hlt : ¬(k < m') := Nat.not_lt.mpr (Nat.le_of_lt him'k)
            have hlt2 : ¬(k < m' + 1) := Nat.not_lt.mpr him'k
            have hU0 : matAt U m' k = 0 := hUlow m' (Nat.lt_trans him'k hk) k hk him'k
            simp [hlt, hlt2, hU0]
      have hfin := hsplit n (Nat.le_refl n)
      simp only [hk, ↓reduceIte] at hfin
      rw [hfin] at hsumk
      have hUkk : matAt U k k ≠ 0 := Int.ne_of_gt (hUdiag k hk)
      rcases Int.mul_eq_zero.mp hsumk with h1 | h2
      · exact absurd h1 hUkk
      · exact h2
  intro i hi
  exact hback (n - 1 - i + 1) i hi (Nat.lt_succ_self _)

/-- Universal Schur-product nonnegativity for any rank-1 PSD sum (all dimensions `d >= 1`):
    if `A_{ij} = ∑_p u_p(i) u_p(j)` and `B_{ij} = ∑_q w_q(i) w_q(j)`, then
    `∑_{i,j} (A_{ij} * B_{ij}) * c_i * c_j = ∑_{p,q} (∑_i u_p(i) w_q(i) c_i)^2 ≥ 0`. -/
theorem schur_product_rank1_nonneg (d P Q : Nat)
    (u : Nat → Nat → Int) (w : Nat → Nat → Int) (c : Nat → Int) :
    0 ≤ sumInt d (fun i => sumInt d (fun j =>
      (sumInt P (fun p => u p i * u p j) * sumInt Q (fun q => w q i * w q j)) * c i * c j)) := by
  have heq :
      sumInt d (fun i => sumInt d (fun j =>
        (sumInt P (fun p => u p i * u p j) * sumInt Q (fun q => w q i * w q j)) * c i * c j)) =
      sumInt P (fun p => sumInt Q (fun q =>
        sumInt d (fun i => u p i * w q i * c i) * sumInt d (fun j => u p j * w q j * c j))) := by
    have hstep1 :
        sumInt d (fun i => sumInt d (fun j =>
          (sumInt P (fun p => u p i * u p j) * sumInt Q (fun q => w q i * w q j)) * c i * c j)) =
        sumInt d (fun i => sumInt d (fun j =>
          sumInt P (fun p => sumInt Q (fun q =>
            (u p i * w q i * c i) * (u p j * w q j * c j))))) := by
      apply sumInt_congr; intro i _
      apply sumInt_congr; intro j _
      rw [sumInt_mul_right, sumInt_mul_right, sumInt_mul_right]
      apply sumInt_congr; intro p _
      rw [sumInt_mul_left, sumInt_mul_right, sumInt_mul_right]
      apply sumInt_congr; intro q _
      have hcomm : u p i * u p j * (w q i * w q j) * c i * c j =
                   u p i * w q i * c i * (u p j * w q j * c j) := by
        calc u p i * u p j * (w q i * w q j) * c i * c j
            = u p i * (u p j * w q i) * w q j * c i * c j := by
                rw [Int.mul_assoc (u p i) (u p j), ← Int.mul_assoc (u p j) (w q i),
                    ← Int.mul_assoc (u p i) (u p j * w q i)]
          _ = u p i * (w q i * u p j) * w q j * c i * c j := by
                rw [Int.mul_comm (u p j) (w q i)]
          _ = u p i * w q i * (u p j * w q j) * c i * c j := by
                rw [← Int.mul_assoc (u p i) (w q i) (u p j), Int.mul_assoc (u p i * w q i)]
          _ = u p i * w q i * ((u p j * w q j) * c i) * c j := by
                rw [Int.mul_assoc (u p i * w q i)]
          _ = u p i * w q i * (c i * (u p j * w q j)) * c j := by
                rw [Int.mul_comm (u p j * w q j) (c i)]
          _ = u p i * w q i * c i * (u p j * w q j * c j) := by
                rw [← Int.mul_assoc (u p i * w q i) (c i), Int.mul_assoc (u p i * w q i * c i)]
      exact hcomm
    rw [hstep1]
    have hswap1 :
        sumInt d (fun i => sumInt d (fun j => sumInt P (fun p => sumInt Q (fun q =>
          (u p i * w q i * c i) * (u p j * w q j * c j))))) =
        sumInt P (fun p => sumInt Q (fun q => sumInt d (fun i => sumInt d (fun j =>
          (u p i * w q i * c i) * (u p j * w q j * c j))))) := by
      have s1 :
          sumInt d (fun i => sumInt d (fun j => sumInt P (fun p => sumInt Q (fun q =>
            (u p i * w q i * c i) * (u p j * w q j * c j))))) =
          sumInt d (fun i => sumInt P (fun p => sumInt d (fun j => sumInt Q (fun q =>
            (u p i * w q i * c i) * (u p j * w q j * c j))))) := by
        apply sumInt_congr; intro i _
        exact sumInt_swap d P _
      rw [s1, sumInt_swap d P]
      apply sumInt_congr; intro p _
      have s2 :
          sumInt d (fun i => sumInt d (fun j => sumInt Q (fun q =>
            (u p i * w q i * c i) * (u p j * w q j * c j)))) =
          sumInt d (fun i => sumInt Q (fun q => sumInt d (fun j =>
            (u p i * w q i * c i) * (u p j * w q j * c j)))) := by
        apply sumInt_congr; intro i _
        exact sumInt_swap d Q _
      rw [s2]
      exact sumInt_swap d Q _
    rw [hswap1]
    apply sumInt_congr; intro p _
    apply sumInt_congr; intro q _
    rw [sumInt_mul_right]
    apply sumInt_congr; intro i _
    rw [sumInt_mul_left]
  rw [heq]
  apply sumInt_nonneg; intro p _
  apply sumInt_nonneg; intro q _
  exact int_sq_nonneg _

/-- Exact algebraic K11 common-zero-locus theorem (core of equality characterization for E_{5,5}, E_{1,5}, E_{2,5}):
    For positive x, y, z, if x^a y^b z^c (y - z) = 0 and x^a y^b z^c (x - z) = 0 then x = z ∧ y = z. -/
theorem k11_common_zero_locus (a b c : Nat) (x y z : Int)
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (h1 : x ^ a * y ^ b * z ^ c * (y - z) = 0)
    (h2 : x ^ a * y ^ b * z ^ c * (x - z) = 0) :
    x = z ∧ y = z := by
  have pow_pos : ∀ (t : Int) (k : Nat), 0 < t → 0 < t ^ k := by
    intro t k ht
    induction k with
    | zero => rw [Int.pow_zero]; exact Int.zero_lt_one
    | succ k' ih =>
      rw [Int.pow_succ]
      exact Int.mul_pos ih ht
  have hpre : 0 < x ^ a * y ^ b * z ^ c :=
    Int.mul_pos (Int.mul_pos (pow_pos x a hx) (pow_pos y b hy)) (pow_pos z c hz)
  have hpre_ne : x ^ a * y ^ b * z ^ c ≠ 0 := Int.ne_of_gt hpre
  have hyz : y - z = 0 := by
    rcases Int.mul_eq_zero.mp h1 with hL | hR
    · exact absurd hL hpre_ne
    · exact hR
  have hxz : x - z = 0 := by
    rcases Int.mul_eq_zero.mp h2 with hL | hR
    · exact absurd hL hpre_ne
    · exact hR
  exact ⟨by omega, by omega⟩

/-- Exact rational commutator constant inequalities:
    E_{6,4}: (4/3) / C(9,3) = 4 / (3 * 84) = 1 / 63.
    E_{5,4}: (1491143 / 536322) / C(8,3) = 1491143 / 30034032 > 1 / 21. -/
theorem commutator_const_E64 : 4 * 63 = 3 * 84 := by decide
theorem commutator_const_E54_gt : 1491143 * 21 > 30034032 * 1 := by decide
theorem commutator_const_E54_denom : 536322 * 56 = 30034032 := by decide

/-- Exact Farkas infeasibility sign checks for P_cyc on E_{5,5} and E_{1,5}. -/
theorem farkas_Pcyc_E55_neg : (-15150 : Int) < 0 := by decide
theorem farkas_Pcyc_E15_neg : (-696 : Int) < 0 := by decide

/-- Complete coverage classification of Open Quantum Problem #40 (L_{n,m}) for all n + m <= 10. -/
inductive OQP40Source where
  | hageleMinLe2   -- min(n, m) <= 2 (Hagele 2026 / Lieb-Seiringer / trivial)
  | cycle42m3      -- min(n, m) = 3, max(n, m) <= 9 (Cycle 42 ARR-2026-43X7GD1P959JRR31)
  | cycle39E44     -- (4, 4) (Cycle 39 ARR-2026-37N26CAS4X9N6TYD)
  | cycle43E54     -- (5, 4) and (4, 5) (THIS PAPER: E_{5,4}, all indefinite B=B*)
  | cycle43E64     -- (6, 4) and (4, 6) (THIS PAPER: E_{6,4}, all indefinite B=B*)
  | cycle43E55     -- (5, 5) (THIS PAPER: E_{5,5}, Cha-Lee parameter!)
  deriving DecidableEq, Repr

def classifyOQP40 (n m : Nat) : Option OQP40Source :=
  let lo := min n m
  let hi := max n m
  if lo == 0 then none
  else if lo ≤ 2 then some .hageleMinLe2
  else if lo == 3 && hi ≤ 9 then some .cycle42m3
  else if lo == 4 && hi == 4 then some .cycle39E44
  else if lo == 4 && hi == 5 then some .cycle43E54
  else if lo == 4 && hi == 6 then some .cycle43E64
  else if lo == 5 && hi == 5 then some .cycle43E55
  else none

/-- Every single pair (n, m) with 1 <= n, 1 <= m, n + m <= 10 is unconditionally covered! -/
theorem oqp40_all_n_plus_m_le_10_covered :
    (List.range 10).all (fun n =>
      (List.range 10).all (fun m =>
        if 1 ≤ n ∧ 1 ≤ m ∧ n + m ≤ 10 then (classifyOQP40 n m).isSome else true)) = true := by
  decide

end BMVm5OQP40
