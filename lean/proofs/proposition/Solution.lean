-- trureturing-ref: 60e05b8f00446405fcf3d4251896a4c004852ef7
import Target
import D5.S3.Quantum.Information.PauliRotationCriticalValues

open D5.S3.Quantum.Information.StabilizerPairLocalUnitaryInequivalence
  (Pauli pauliMatrix tensorOp wordOp)
open D5.S3.Quantum.Information.PauliRotationCriticalValues (NonIdentityPauli)

private def targetPauli : Pauli → TwoQubitCriticalValues.Pauli
  | .I => .I
  | .X => .X
  | .Y => .Y
  | .Z => .Z

private theorem targetPauli_eq_I (p : Pauli) : targetPauli p = .I ↔ p = .I := by
  cases p <;> simp [targetPauli]

private def targetWord (p : NonIdentityPauli) : TwoQubitCriticalValues.PauliWord :=
  ⟨fun i => targetPauli (p.val i), by
    intro h
    apply p.property
    funext i
    exact (targetPauli_eq_I (p.val i)).mp (congrFun h i)⟩

private theorem targetPauli_matrix (p : Pauli) :
    TwoQubitCriticalValues.pauliMatrix (targetPauli p) = pauliMatrix p := by
  cases p <;> rfl

private theorem targetWord_matrix (p : NonIdentityPauli) :
    TwoQubitCriticalValues.wordMatrix (targetWord p) = wordOp p.val := by
  unfold TwoQubitCriticalValues.wordMatrix wordOp tensorOp
  simp only [targetWord, targetPauli_matrix]

private theorem targetCircuit_eq (P : Fin 15 → NonIdentityPauli) :
    TwoQubitCriticalValues.circuit (fun j => targetWord (P j)) =
      D5.S3.Quantum.Information.PauliRotationCriticalValues.circuit P := by
  funext angles
  simp only [TwoQubitCriticalValues.circuit,
    D5.S3.Quantum.Information.PauliRotationCriticalValues.circuit,
    TwoQubitCriticalValues.rotation,
    D5.S3.Quantum.Information.PauliRotationCriticalValues.rotation, targetWord_matrix]

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro h
  unfold wishpool_target_prop at h
  refine D5.S3.Quantum.Information.PauliRotationCriticalValues.result ?_
  intro P hP
  have hcircuit := targetCircuit_eq P
  have hrank : TwoQubitCriticalValues.derivativeRank (fun j => targetWord (P j)) =
      D5.S3.Quantum.Information.PauliRotationCriticalValues.derivativeRank P := by
    funext angles
    unfold TwoQubitCriticalValues.derivativeRank
      D5.S3.Quantum.Information.PauliRotationCriticalValues.derivativeRank
    rw [hcircuit]
  have hcritical : TwoQubitCriticalValues.critical (fun j => targetWord (P j)) =
      D5.S3.Quantum.Information.PauliRotationCriticalValues.critical P := by
    unfold TwoQubitCriticalValues.critical
      D5.S3.Quantum.Information.PauliRotationCriticalValues.critical
    rw [hrank]
  have hbound := h (fun j => targetWord (P j)) (by simpa only [hrank] using hP)
  simpa only [hcircuit, hcritical] using hbound
