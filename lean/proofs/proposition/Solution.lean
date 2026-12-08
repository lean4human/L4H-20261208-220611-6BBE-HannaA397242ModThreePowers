-- trureturing-ref: 6daa4c1eb7e4b9bf2fc02d74c90caca6805d2a29
import Target
import D5.S1.Recurrence.Residue.ExponentialSquareWeightTernarySupport

open PowerSeries

private theorem exponentConstant (a : ℕ → ℤ) :
    constantCoeff (OEISA397242.exponent a) = 0 := by
  simp [OEISA397242.exponent]

private theorem coeffXDerivative (f : PowerSeries ℚ) (n : ℕ) :
    coeff n (X * PowerSeries.derivative f) = coeff n f * (n : ℚ) := by
  cases n with
  | zero => simp
  | succ n => simp only [coeff_succ_X_mul, coeff_derivative, Nat.cast_add, Nat.cast_one]

theorem wishpool_solution : wishpool_target_prop := by
  intro a hexp n hn
  let m := X * PowerSeries.derivative (OEISA397242.exponent a)
  have hsubst : HasSubst (OEISA397242.exponent a) :=
    HasSubst.of_constantCoeff_zero' (exponentConstant a)
  have ha0 : (a 0 : ℚ) = 1 := by
    have h := congrArg (constantCoeff (R := ℚ)) hexp
    change (a 0 : ℚ) = constantCoeff ((exp ℚ).subst (OEISA397242.exponent a)) at h
    rwa [constantCoeff_eq, constantCoeff_subst_of_constantCoeff_zero (exponentConstant a),
      constantCoeff_exp, map_one] at h
  have hd : PowerSeries.derivative (OEISA397242.series a) =
      PowerSeries.derivative (OEISA397242.exponent a) * OEISA397242.series a := by
    rw [hexp, derivative_subst hsubst, derivative_exp, mul_comm]
  have hd' : X * PowerSeries.derivative (OEISA397242.series a) =
      m * OEISA397242.series a := by
    rw [hd, ← mul_assoc]
  have hweight (j : ℕ) (hj : 2 ≤ j) :
      coeff j m = ((j : ℚ) ^ 2 - 1) * (a j : ℚ) / j := by
    have hjq : (j : ℚ) ≠ 0 := by exact_mod_cast (show j ≠ 0 by omega)
    change coeff j (X * PowerSeries.derivative (OEISA397242.exponent a)) = _
    rw [coeffXDerivative]
    simp only [OEISA397242.exponent, coeff_mk, ite_eq_right (show j ≠ 0 by omega),
      ite_eq_right (show j ≠ 1 by omega)]
    field_simp
  have he := D5.S1.Recurrence.Residue.ExponentialSquareWeightCatalanParity.generating_unique
    (fun j => (a j : ℚ)) m ha0
    (by simp [m])
    (by rw [show coeff 1 m = _ from coeffXDerivative _ 1]
        simp [OEISA397242.exponent])
    hweight hd' n
  have ha : a n = D5.S1.Recurrence.Residue.ExponentialSquareWeightCatalanParity.a n := by
    exact_mod_cast he
  rw [ha]
  exact D5.S1.Recurrence.Residue.ExponentialSquareWeightTernarySupport.hanna_conjecture_one n hn
