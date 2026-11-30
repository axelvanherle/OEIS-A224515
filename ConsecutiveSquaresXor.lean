import Std

namespace OEISA224515

private theorem xor_add_twice_and (a b : Nat) : (a ^^^ b) + 2 * (a &&& b) = a + b := by
  induction b using Nat.div2Induction generalizing a with
  | ind b ih =>
    obtain (rfl | hb) := Nat.eq_zero_or_pos b
    · simp
    · have h := ih hb (a := a / 2)
      have hx := Nat.mod_add_div (a ^^^ b) 2
      have hl := Nat.mod_add_div (a &&& b) 2
      rw [Nat.xor_div_two, show (a ^^^ b) % 2 = (a % 2 ^^^ b % 2) by
        simpa using (Nat.xor_mod_two_pow (a := a) (b := b) (n := 1))] at hx
      rw [Nat.and_div_two, show (a &&& b) % 2 = (a % 2 &&& b % 2) by
        simpa using (Nat.and_mod_two_pow (a := a) (b := b) (n := 1))] at hl
      obtain (ha | ha) := Nat.mod_two_eq_zero_or_one a <;>
        obtain (hb' | hb') := Nat.mod_two_eq_zero_or_one b <;>
        simp [ha, hb'] at hx hl <;> omega

private def square (x : Int) : Nat := x.natAbs ^ 2

private theorem cast_square (x : Int) : (square x : Int) = x ^ 2 := by
  simpa only [square, Int.natCast_pow] using Int.natAbs_pow_two x

private theorem square_neg (x : Int) : square (-x) = square x := by
  simp [square]

private theorem xor_reflection (x : Int) :
    square (-1 - x) ^^^ square (-1 - x + 1) = square x ^^^ square (x + 1) := by
  rw [show -1 - x = -(x + 1) by omega, show -(x + 1) + 1 = -x by omega,
    square_neg, square_neg, Nat.xor_comm]

-- Rewriting the XOR equation with the carry identity gives a linear
-- equation in the index and the masked square.
private theorem masked_constraint {x : Int} {target : Nat} :
    square x ^^^ square (x + 1) = target ↔
      2 * (x + ((square x &&& target : Nat) : Int)) + 1 = (target : Int) := by
  have hSwap : square x ^^^ square (x + 1) = target ↔
      square x ^^^ target = square (x + 1) := by
    constructor <;> intro h <;>
      rw [← h, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
  rw [hSwap, ← Int.natCast_inj]
  have hInt := congrArg Int.ofNat (xor_add_twice_and (square x) target)
  change (((square x ^^^ target) + 2 * (square x &&& target) : Nat) : Int) =
    ((square x + target : Nat) : Int) at hInt
  simp only [Int.natCast_add, Int.natCast_mul, cast_square,
    show ((2 : Nat) : Int) = 2 from rfl] at hInt
  have hSquare : (x + 1) ^ 2 = x ^ 2 + 2 * x + 1 := by grind
  rw [cast_square, hSquare]
  constructor <;> intro h <;> omega

-- An AND mask preserves equality in the lowest n bits.
private theorem mask_preserves_congruence {x y : Int} (target n : Nat)
    (h : (2 : Int) ^ n ∣ x ^ 2 - y ^ 2) :
    (2 : Int) ^ n ∣
      ((square x &&& target : Nat) : Int) - ((square y &&& target : Nat) : Int) := by
  have hPow : ((2 ^ n : Nat) : Int) = (2 : Int) ^ n := by simp
  apply Int.dvd_iff_emod_eq_zero.mpr
  apply Int.emod_eq_emod_iff_emod_sub_eq_zero.mp
  rw [← hPow, ← Int.natCast_emod, ← Int.natCast_emod, Int.natCast_inj]
  simp only [Nat.and_mod_two_pow]
  congr 1
  rw [← Int.natCast_inj, Int.natCast_emod, Int.natCast_emod, hPow, cast_square, cast_square]
  exact Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.dvd_iff_emod_eq_zero.mp h)

private theorem mask_lifts_congruence {x y : Int} (target n : Nat)
    (hDiff : (2 : Int) ^ n ∣ x - y) (hEven : (2 : Int) ∣ x + y) :
    (2 : Int) ^ (n + 1) ∣
      ((square x &&& target : Nat) : Int) - ((square y &&& target : Nat) : Int) := by
  apply mask_preserves_congruence target (n + 1)
  rw [show x ^ 2 - y ^ 2 = (x - y) * (x + y) by grind, Int.pow_succ]
  exact Int.mul_dvd_mul hDiff hEven

private theorem equal_of_same_parity {x y : Int}
    (hParity : x % 2 = y % 2)
    (hXor : square x ^^^ square (x + 1) = square y ^^^ square (y + 1)) : x = y := by
  let target := square y ^^^ square (y + 1)
  have hX := masked_constraint.mp hXor
  have hY := (masked_constraint (x := y) (target := target)).mp rfl
  change 2 * (x + ((square x &&& target : Nat) : Int)) + 1 = (target : Int) at hX
  have hDiff : ((square x &&& target : Nat) : Int) - ((square y &&& target : Nat) : Int) =
      -(x - y) := by omega
  have hEven : (2 : Int) ∣ x + y := Int.dvd_iff_emod_eq_zero.mpr (by omega)
  have hPow (n : Nat) : (2 : Int) ^ n ∣ x - y := by
    induction n with
    | zero => simp
    | succ n ih =>
      have hMask := mask_lifts_congruence target n ih hEven
      rwa [hDiff, Int.dvd_neg] at hMask
  let n := (x - y).natAbs
  have hNat : 2 ^ n ∣ n := by
    simpa only [Int.natAbs_pow, show (2 : Int).natAbs = 2 from rfl] using
      (Int.natAbs_dvd_natAbs.mpr (hPow n))
  have hZero := Nat.eq_zero_of_dvd_of_lt hNat (Nat.lt_two_pow_self (n := n))
  have : x - y = 0 := Int.natAbs_eq_zero.mp hZero
  omega

/-- The XOR of the squares of consecutive natural numbers determines the
    starting number uniquely. In particular, this proves the uniqueness
    conjecture for odd-square targets in OEIS A224515. -/
theorem consecutive_squares_xor_injective {a b : Nat}
    (h : (a ^ 2 ^^^ (a + 1) ^ 2) = (b ^ 2 ^^^ (b + 1) ^ 2)) : a = b := by
  have hInt : square a ^^^ square ((a : Int) + 1) =
      square b ^^^ square ((b : Int) + 1) := by
    simpa only [square, ← Int.natCast_add_one, Int.natAbs_natCast] using h
  by_cases hParity : (a : Int) % 2 = (b : Int) % 2
  · exact Int.ofNat_inj.mp (equal_of_same_parity hParity hInt)
  · have hOtherParity : (a : Int) % 2 = (-1 - (b : Int)) % 2 := by omega
    have hOtherXor : square a ^^^ square ((a : Int) + 1) =
        square (-1 - (b : Int)) ^^^ square (-1 - (b : Int) + 1) := by
      rw [xor_reflection, hInt]
    have hImpossible := equal_of_same_parity hOtherParity hOtherXor
    omega

/-- OEIS A224515, conjecture 2, with the odd-square target written explicitly. -/
theorem odd_square_target_unique (n a b : Nat)
    (ha : a ^ 2 ^^^ (a + 1) ^ 2 = (2 * n + 1) ^ 2)
    (hb : b ^ 2 ^^^ (b + 1) ^ 2 = (2 * n + 1) ^ 2) : a = b :=
  consecutive_squares_xor_injective (ha.trans hb.symm)

private def step (n : Nat) (x : Int) : Int :=
  2 * (n : Int) - ((square x &&& (4 * n + 1) : Nat) : Int)

private def iterate (n : Nat) : Nat → Int
  | 0 => 0
  | j + 1 => step n (iterate n j)

private theorem step_even (n : Nat) {x : Int} (hEven : x % 2 = 0) :
    step n x % 2 = 0 := by
  have hSquare : square x % 2 = 0 := by
    apply Int.natCast_inj.mp
    rw [Int.natCast_emod, cast_square]
    change x ^ 2 % 2 = 0
    simp [show x ^ 2 = x * x by grind, Int.mul_emod, hEven]
  have hMask : (square x &&& (4 * n + 1)) % 2 = 0 := by
    rw [show (square x &&& (4 * n + 1)) % 2 =
      (square x % 2) &&& ((4 * n + 1) % 2) by
        simpa using (Nat.and_mod_two_pow (a := square x) (b := 4 * n + 1) (n := 1)),
      hSquare, Nat.zero_and]
  have hMaskInt := congrArg Int.ofNat hMask
  change (((square x &&& (4 * n + 1)) % 2 : Nat) : Int) = 0 at hMaskInt
  rw [Int.natCast_emod] at hMaskInt
  unfold step
  omega

private theorem iterate_even (n j : Nat) : iterate n j % 2 = 0 := by
  induction j with
  | zero => rfl
  | succ j ih => exact step_even n ih

private theorem iterate_difference (n j : Nat) :
    (2 : Int) ^ j ∣ iterate n (j + 1) - iterate n j := by
  induction j with
  | zero => simp
  | succ j ih =>
    let x := iterate n (j + 1)
    let y := iterate n j
    have hx := iterate_even n (j + 1)
    have hy := iterate_even n j
    have hEven : (2 : Int) ∣ x + y := Int.dvd_iff_emod_eq_zero.mpr (by
      change (iterate n (j + 1) + iterate n j) % 2 = 0
      omega)
    have hMask := mask_lifts_congruence (4 * n + 1) j ih hEven
    change (2 : Int) ^ (j + 1) ∣ step n x - step n y
    have hStep : step n x - step n y =
        -(((square x &&& (4 * n + 1) : Nat) : Int) -
          ((square y &&& (4 * n + 1) : Nat) : Int)) := by
      unfold step
      omega
    rwa [hStep, Int.dvd_neg]

private theorem step_bounds (n : Nat) (x : Int) :
    -(2 * (n : Int)) - 1 ≤ step n x ∧ step n x ≤ 2 * (n : Int) := by
  have hHigh : (square x &&& (4 * n + 1)) ≤ 4 * n + 1 := Nat.and_le_right
  unfold step
  omega

private theorem fixed_point (n : Nat) : ∃ x : Int, step n x = x := by
  let j := 4 * n + 1
  let x := iterate n (j + 1)
  let y := iterate n j
  have hx : -(2 * (n : Int)) - 1 ≤ x ∧ x ≤ 2 * (n : Int) :=
    step_bounds n (iterate n j)
  have hy : -(2 * (n : Int)) - 1 ≤ y ∧ y ≤ 2 * (n : Int) := by
    change -(2 * (n : Int)) - 1 ≤ step n (iterate n (4 * n)) ∧
      step n (iterate n (4 * n)) ≤ 2 * (n : Int)
    exact step_bounds n _
  have hAbs : (x - y).natAbs ≤ j := by dsimp [j]; omega
  have hSize : (x - y).natAbs < ((2 : Int) ^ j).natAbs := by
    rw [Int.natAbs_pow, show (2 : Int).natAbs = 2 from rfl]
    exact Nat.lt_of_le_of_lt hAbs Nat.lt_two_pow_self
  have hZero := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (iterate_difference n j) hSize
  exact ⟨y, by change x = y; omega⟩

/-- Every target congruent to 1 modulo 4 occurs as the XOR of consecutive
    squares. This includes every odd square. -/
theorem target_one_mod_four_has_representation (n : Nat) :
    ∃ k : Nat, (k ^ 2 ^^^ (k + 1) ^ 2) = 4 * n + 1 := by
  obtain ⟨x, hFixed⟩ := fixed_point n
  have hXor : square x ^^^ square (x + 1) = 4 * n + 1 := by
    apply masked_constraint.mpr
    unfold step at hFixed
    omega
  have nonnegative_solution (z : Int) (hz : 0 ≤ z)
      (hSolution : square z ^^^ square (z + 1) = 4 * n + 1) :
      ∃ k : Nat, (k ^ 2 ^^^ (k + 1) ^ 2) = 4 * n + 1 := by
    refine ⟨z.toNat, ?_⟩
    change square (z.toNat : Int) ^^^ square ((z.toNat + 1 : Nat) : Int) = 4 * n + 1
    rwa [Int.natCast_add_one, Int.toNat_of_nonneg hz]
  by_cases h : 0 ≤ x
  · exact nonnegative_solution x h hXor
  · exact nonnegative_solution (-1 - x) (by omega) (xor_reflection x |>.trans hXor)

private theorem square_mod_four (n : Nat) : n ^ 2 % 4 = n % 2 := by
  have hCases : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
  rw [Nat.pow_mod, ← Nat.mod_mod_of_dvd n (show 2 ∣ 4 by decide)]
  rcases hCases with h | h | h | h <;> simp [h]

private theorem xor_mod_four (n : Nat) : (n ^ 2 ^^^ (n + 1) ^ 2) % 4 = 1 := by
  rw [show (4 : Nat) = 2 ^ 2 by decide, Nat.xor_mod_two_pow]
  change (n ^ 2 % 4 ^^^ (n + 1) ^ 2 % 4) = 1
  rw [square_mod_four, square_mod_four]
  rcases Nat.mod_two_eq_zero_or_one n with h | h <;> simp [Nat.add_mod n 1 2, h]

/-- The XOR map takes each natural number congruent to 1 modulo 4 exactly once. -/
theorem target_exists_unique_iff (target : Nat) :
    (∃ k : Nat, (k ^ 2 ^^^ (k + 1) ^ 2) = target ∧
      ∀ j : Nat, (j ^ 2 ^^^ (j + 1) ^ 2) = target → j = k) ↔ target % 4 = 1 := by
  constructor
  · rintro ⟨k, hk, _⟩
    rw [← hk]
    exact xor_mod_four k
  · intro hMod
    have hTarget : target = 4 * (target / 4) + 1 := by omega
    obtain ⟨k, hk⟩ := target_one_mod_four_has_representation (target / 4)
    rw [← hTarget] at hk
    exact ⟨k, hk, fun j hj => consecutive_squares_xor_injective (hj.trans hk.symm)⟩

/-- Both conjectures in OEIS A224515, expressed as existence and uniqueness. -/
theorem odd_square_target_exists_unique (n : Nat) :
    ∃ k : Nat, (k ^ 2 ^^^ (k + 1) ^ 2) = (2 * n + 1) ^ 2 ∧
      ∀ j : Nat, (j ^ 2 ^^^ (j + 1) ^ 2) = (2 * n + 1) ^ 2 → j = k := by
  obtain ⟨k, hk⟩ := target_one_mod_four_has_representation (n ^ 2 + n)
  have hTarget : (2 * n + 1) ^ 2 = 4 * (n ^ 2 + n) + 1 := by grind
  rw [← hTarget] at hk
  exact ⟨k, hk, fun j hj => odd_square_target_unique n j k hj hk⟩

end OEISA224515

#check OEISA224515.target_exists_unique_iff
#print axioms OEISA224515.target_exists_unique_iff
#check OEISA224515.odd_square_target_exists_unique
#print axioms OEISA224515.odd_square_target_exists_unique
