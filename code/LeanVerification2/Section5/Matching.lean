import Lean

/-!
The finite matching witnesses in Section 5. All arithmetic is in Fin 101.
The Riley calculation uses first derivatives modulo 101. For the quartic
invariants we check the defining formulas and explicit Bézout identities.
The lift and the topological consequences lie outside this finite calculation.
-/

set_option autoImplicit false

namespace Trefoil.Section5Matching

set_option maxRecDepth 12000
set_option maxHeartbeats 2000000

abbrev F101 := Fin 101

private def fieldPow (a : F101) : Nat → F101
  | 0 => 1
  | n + 1 => a * fieldPow a n

private def recip (a : F101) : F101 := fieldPow a 99

/-- Value and first derivative at the chosen Riley coordinate. -/
private structure Jet where
  value : F101
  derivative : F101
  deriving DecidableEq

private def constantJet (a : F101) : Jet := ⟨a, 0⟩

private instance : Add Jet :=
  ⟨fun a b => ⟨a.value + b.value, a.derivative + b.derivative⟩⟩

private instance : Neg Jet :=
  ⟨fun a => ⟨-a.value, -a.derivative⟩⟩

private instance : Mul Jet :=
  ⟨fun a b => ⟨a.value * b.value, a.value * b.derivative + a.derivative * b.value⟩⟩

private structure Mat₂ where
  a₁₁ : Jet
  a₁₂ : Jet
  a₂₁ : Jet
  a₂₂ : Jet
  deriving DecidableEq

private def identity : Mat₂ := ⟨constantJet 1, constantJet 0, constantJet 0, constantJet 1⟩

private def multiply (a b : Mat₂) : Mat₂ :=
  ⟨a.a₁₁ * b.a₁₁ + a.a₁₂ * b.a₂₁, a.a₁₁ * b.a₁₂ + a.a₁₂ * b.a₂₂,
    a.a₂₁ * b.a₁₁ + a.a₂₂ * b.a₂₁, a.a₂₁ * b.a₁₂ + a.a₂₂ * b.a₂₂⟩

/-- This is the inverse for the determinant-one matrices in the word. -/
private def adjugate (a : Mat₂) : Mat₂ := ⟨a.a₂₂, -a.a₁₂, -a.a₂₁, a.a₁₁⟩

private def valueMatrix (a : Mat₂) : Mat₂ :=
  ⟨constantJet a.a₁₁.value, constantJet a.a₁₂.value, constantJet a.a₂₁.value, constantJet a.a₂₂.value⟩

private def matrixPow (a : Mat₂) : Nat → Mat₂
  | 0 => identity
  | n + 1 => multiply a (matrixPow a n)

private def trace (a : Mat₂) : F101 := a.a₁₁.value + a.a₂₂.value

private structure RileyCheck where
  rileyValue : F101
  rileyDerivative : F101
  longitudeTrace : F101
  h : F101
  matrixRelator : Bool
  peripheralCommutes : Bool
  denominatorsInvertible : Bool
  irreduciblePair : Bool
  deriving DecidableEq

/-- Petersen's word, relator and longitude for the double-twist knot J(4, 2n). -/
private def rileyCheck (negative : Bool) (q z : F101) : RileyCheck :=
  let qInv := recip q
  let A : Mat₂ := ⟨constantJet q, constantJet 1, constantJet 0, constantJet qInv⟩
  let B : Mat₂ := ⟨constantJet q, constantJet 0, ⟨z, 1⟩, constantJet qInv⟩
  let word := [A, adjugate B, A, adjugate B, adjugate A, B, adjugate A, B]
  let raise := fun w => matrixPow (if negative then adjugate w else w) 6
  let power := raise (word.foldl multiply identity)
  let riley := constantJet (q - qInv) * power.a₁₂ + power.a₂₂
  let powerAtZ := valueMatrix power
  let longitude := multiply powerAtZ (valueMatrix (raise (word.reverse.foldl multiply identity)))
  let meridianTrace := trace A
  let longitudeTrace := trace longitude
  let denominator := meridianTrace * meridianTrace - 4
  let h := (longitudeTrace * longitudeTrace - 4) * recip denominator
  ⟨riley.value, riley.derivative, longitudeTrace, h,
    decide (multiply A powerAtZ = multiply powerAtZ (valueMatrix B)),
    decide (multiply A longitude = multiply longitude A),
    decide (q * qInv = 1 ∧ denominator * recip denominator = 1),
    decide (z ≠ 0 ∧ z + (q - qInv) * (q - qInv) ≠ 0)⟩

/-- Coefficients in ascending order. Keeping intermediate zeros is harmless. -/
private abbrev Poly := List F101

private def polyAdd : Poly → Poly → Poly
  | [], q => q
  | p, [] => p
  | a :: p, b :: q => (a + b) :: polyAdd p q

private def scale (a : F101) (p : Poly) : Poly := p.map (a * ·)

private def shift (n : Nat) (p : Poly) : Poly := List.replicate n 0 ++ p

private def polyMul : Poly → Poly → Poly
  | [], _ => []
  | a :: p, q => polyAdd (scale a q) (0 :: polyMul p q)

private instance : Add Poly := ⟨polyAdd⟩
private instance : Neg Poly := ⟨scale (-1)⟩
private instance : Sub Poly := ⟨fun p q => p + (-q)⟩
private instance : Mul Poly := ⟨polyMul⟩

private def normal (p : Poly) : Poly := (p.reverse.dropWhile (· == 0)).reverse

private def degree (p : Poly) : Nat := (normal p).length - 1

private structure QuarticInvariants where
  i : Poly
  j : Poly
  nondegenerateConics : Bool

/-- OpenAI's equations (3.6)–(3.7) with the same numerical input in both bars.
The two matching variables in these equations are independent even though
the meridian eigenvalue and peripheral ratio are specialized to the same values.
-/
private def quarticInvariants (q h : F101) : QuarticInvariants :=
  let qInv := recip q
  let c := q + qInv
  let delta := q - qInv
  let deltaInv := recip delta
  let alpha := -qInv * deltaInv
  let beta := q * deltaInv
  let gamma := -deltaInv
  let epsilon := deltaInv
  let centerDenominator := h * (4 - c * c)
  let xCenter := 2 * recip centerDenominator
  let yCenter := c * xCenter * recip 2
  let hInv := recip h
  let b := (xCenter - 2) * hInv -
    (xCenter * xCenter + yCenter * yCenter + c * c - c * xCenter * yCenter - 4)
  -- The conic coordinates and their two auxiliary functions, with poles cleared.
  let tx : Poly := [beta * b, xCenter, alpha]
  let ty : Poly := [epsilon * b, yCenter, gamma]
  let t2A := tx * tx - shift 2 [4]
  let tB := scale hInv ty + shift 1 [4 - c * c - 2 * hInv]
  -- The denominators of the five quartic coefficients are T^2, 1, T^3, T, T^4.
  let a₄ := scale (alpha * alpha) t2A
  let a₃ := 4 * gamma
  let a₂ := scale (2 * alpha * beta) (t2A * tB) - shift 1 (scale 4 t2A) - shift 3 [8]
  let a₁ := scale (4 * epsilon) tB
  let a₀ := scale (beta * beta) (t2A * tB * tB)
  let i := scale 12 (a₄ * a₀) - shift 5 (scale (3 * a₃) a₁) + a₂ * a₂
  let j := scale 72 (a₄ * a₂ * a₀) + shift 5 (scale (9 * a₃) (a₂ * a₁))
    - shift 5 (scale 27 (a₄ * a₁ * a₁)) - shift 5 (scale (27 * a₃ * a₃) a₀)
    - scale 2 (a₂ * a₂ * a₂)
  ⟨i, j, decide (q * qInv = 1 ∧ delta * deltaInv = 1 ∧
    centerDenominator * recip centerDenominator = 1 ∧ h * hInv = 1 ∧ b ≠ 0 ∧ normal tB ≠ [])⟩

/-- The two normalized invariants have the required degrees and an explicit
Bézout identity over the residue field. -/
private def matchingCheck (q h : F101) (a b : Poly) : Prop :=
  let forms := quarticInvariants q h
  forms.nondegenerateConics = true ∧ degree forms.i = 12 ∧ degree forms.j = 18 ∧
    normal (a * forms.i + b * forms.j) = [1]

/-- The witness used in the paper. The two bars both specialize to (q,z,h)=(4,23,22). -/
theorem section5_riley_positive :
    rileyCheck false 4 23 = ⟨0, 16, 15, 22, true, true, true, true⟩ := by
  decide

theorem section5_matching_positive :
    matchingCheck 4 22
      [53, 23, 73, 36, 4, 48, 60, 81, 21, 38, 10, 56, 100, 36, 54, 81, 0, 27]
      [21, 66, 54, 69, 38, 45, 27, 9, 24, 10, 74, 40] := by
  unfold matchingCheck
  decide

/-- The complementary witness for the other sign of the twist exponent. -/
theorem section5_riley_negative :
    rileyCheck true 5 67 = ⟨0, 77, 96, 33, true, true, true, true⟩ := by
  decide

theorem section5_matching_negative :
    matchingCheck 5 33
      [69, 37, 66, 93, 92, 37, 72, 52, 88, 61, 7, 9, 19, 25, 100, 78, 11, 96]
      [32, 6, 69, 53, 77, 42, 50, 73, 0, 15, 33, 29] := by
  unfold matchingCheck
  decide

end Trefoil.Section5Matching
