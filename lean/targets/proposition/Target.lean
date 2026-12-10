import Mathlib

open MeasureTheory
open scoped BigOperators Matrix.Norms.Frobenius ENNReal

inductive TwoQubitCriticalValues.Pauli
  | I | X | Y | Z

abbrev TwoQubitCriticalValues.BasisState := Fin 2 → Fin 2
abbrev TwoQubitCriticalValues.Mat :=
  Matrix TwoQubitCriticalValues.BasisState TwoQubitCriticalValues.BasisState ℂ
abbrev TwoQubitCriticalValues.Param := Fin 15 → ℝ
abbrev TwoQubitCriticalValues.PauliWord :=
  {p : Fin 2 → TwoQubitCriticalValues.Pauli // p ≠ (fun _ => TwoQubitCriticalValues.Pauli.I)}

def TwoQubitCriticalValues.pauliX : Matrix (Fin 2) (Fin 2) ℂ :=
  !![0, 1; 1, 0]

def TwoQubitCriticalValues.pauliZ : Matrix (Fin 2) (Fin 2) ℂ :=
  !![1, 0; 0, -1]

noncomputable def TwoQubitCriticalValues.pauliMatrix :
    TwoQubitCriticalValues.Pauli → Matrix (Fin 2) (Fin 2) ℂ
  | .I => 1
  | .X => TwoQubitCriticalValues.pauliX
  | .Y => Complex.I • (TwoQubitCriticalValues.pauliX * TwoQubitCriticalValues.pauliZ)
  | .Z => TwoQubitCriticalValues.pauliZ

noncomputable def TwoQubitCriticalValues.wordMatrix (p : TwoQubitCriticalValues.PauliWord) :
    TwoQubitCriticalValues.Mat :=
  Matrix.of fun x y => ∏ i, TwoQubitCriticalValues.pauliMatrix (p.val i) (x i) (y i)

noncomputable def TwoQubitCriticalValues.rotation (p : TwoQubitCriticalValues.PauliWord)
    (angle : ℝ) : TwoQubitCriticalValues.Mat :=
  Real.cos (angle / 2) • (1 : TwoQubitCriticalValues.Mat) -
    Real.sin (angle / 2) • (Complex.I • TwoQubitCriticalValues.wordMatrix p)

noncomputable def TwoQubitCriticalValues.circuit (P : Fin 15 → TwoQubitCriticalValues.PauliWord)
    (angles : TwoQubitCriticalValues.Param) : TwoQubitCriticalValues.Mat :=
  (List.ofFn (fun j : Fin 15 => TwoQubitCriticalValues.rotation (P j) (angles j))).prod

noncomputable def TwoQubitCriticalValues.derivativeRank
    (P : Fin 15 → TwoQubitCriticalValues.PauliWord) (angles : TwoQubitCriticalValues.Param) : ℕ :=
  Module.finrank ℝ
    (LinearMap.range ((fderiv ℝ (TwoQubitCriticalValues.circuit P) angles).toLinearMap))

def TwoQubitCriticalValues.critical (P : Fin 15 → TwoQubitCriticalValues.PauliWord) :
    Set TwoQubitCriticalValues.Param :=
  {angles | TwoQubitCriticalValues.derivativeRank P angles < 15}

/-- The two-qubit Pauli product rotation case of Conjecture 3, using Hausdorff dimension. -/
def wishpool_target_prop : Prop :=
  ∀ P : Fin 15 → TwoQubitCriticalValues.PauliWord,
    (∀ᵐ angles ∂(volume : Measure TwoQubitCriticalValues.Param),
      TwoQubitCriticalValues.derivativeRank P angles = 15) →
    dimH (TwoQubitCriticalValues.circuit P '' TwoQubitCriticalValues.critical P) ≤ (13 : ℝ≥0∞)
