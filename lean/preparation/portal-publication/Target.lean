import Mathlib.RingTheory.PowerSeries.Exp

/-- The ordinary generating series of an integer sequence, over the rationals. -/
def OEISA397242.series (a : ℕ → ℤ) : PowerSeries ℚ :=
  PowerSeries.mk (fun n => (a n : ℚ))

/-- The exponent in the defining ordinary generating function of OEIS A397242. -/
def OEISA397242.exponent (a : ℕ → ℤ) : PowerSeries ℚ :=
  PowerSeries.mk (fun n =>
    if n = 0 then 0 else if n = 1 then 1 else
      ((n : ℚ) ^ 2 - 1) * (a n : ℚ) / (n : ℚ) ^ 2)

/-- Paul D. Hanna's residue-one conjecture in OEIS A397242. -/
def wishpool_target_prop : Prop :=
  ∀ a : ℕ → ℤ,
    OEISA397242.series a = (PowerSeries.exp ℚ).subst (OEISA397242.exponent a) →
    ∀ n : ℕ, 0 < n →
      (a n % 3 = 1 ↔ (∃ k : ℕ, n + 2 = 3 ^ k) ∨ (∃ k : ℕ, n + 2 = 2 * 3 ^ k))
