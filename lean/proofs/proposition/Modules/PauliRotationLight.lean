import D5.S3.Quantum.Information.PauliRotationCriticalValues
import Batteries.Tactic.OpenPrivate

/-! The two-qubit Pauli rotation counterexample with a kernel-light direction step.

The trureturing module `PauliRotationCriticalValues` (60e05b8f) evaluates the
derivative `gD point` at the direction `v` through the private step `gD_eval`,
whose proof rewrites with `ContinuousLinearMap.comp_apply` on
`(detDiff M).comp L`. NanoDa overflows its stack while checking that step: even
`ContinuousLinearMap.comp_apply (detDiff X) L w` for variables `X`, `L` and `w`
aborts it. The same composition lemma proved once for an arbitrary functional on
`Fin 15 → Fin 15 → ℝ` (`comp_apply_det`) and then applied to `detDiff` passes.

This module writes the derivative directly with `J_D witnessP α`, proves its
strict derivative property with the trureturing lemma `det_comp_strict`
(`gN_strict`) and evaluates it at `v` through `comp_apply_det`
(`gN_direction`). The proofs that consume the direction (`criticalA_range`,
`critical_dim_lower`, `full_rank_ae` and `result`) follow the trureturing proofs
with this derivative in place of `gD`; every other step is the trureturing
declaration, reached with `open private`. -/

open MeasureTheory
open scoped Matrix.Norms.Frobenius ENNReal

namespace PauliRotationLight

open D5.S3.Quantum.Information.PauliRotationCriticalValues
open Matrix

open private witnessP point v g normalize detDiff J_H J_D J_strict normalized_witness
  det_derivative_D normalized_pivot contracted_derivative normalize_apply det_comp_strict
  criticalL criticalT Q criticalL_right_inverse criticalL_kernel prod_range_top g_point
  g_zero_iff critical_eq_det_zero circuit_strict g_analytic derivative_rank
  from D5.S3.Quantum.Information.PauliRotationCriticalValues

/-- Composition of continuous linear maps applied to a vector, for the spaces used below. -/
theorem comp_apply_det (T : (Fin 15 → Fin 15 → ℝ) →L[ℝ] ℝ)
    (L : Param →L[ℝ] (Fin 15 → Fin 15 → ℝ)) (w : Param) :
    T.comp L w = T (L w) :=
  _root_.ContinuousLinearMap.comp_apply _ _ _

/-- A continuous linear functional equal to zero vanishes at every vector. -/
theorem eval_of_eq_zero (T : Param →L[ℝ] ℝ) (hT : T = 0) (w : Param) : T w = 0 := by
  rw [hT]
  rfl

/-- `g` has the strict derivative `(detDiff (normalize (J_H witnessP α))).comp
(normalize.comp (J_D witnessP α))` at every `α`. -/
theorem gN_strict (α : Param) :
    HasStrictFDerivAt g ((detDiff (normalize (J_H witnessP α))).comp
      (ContinuousLinearMap.comp normalize (J_D witnessP α))) α :=
  det_comp_strict (normalize.hasStrictFDerivAt.comp α (J_strict witnessP α))

/-- The derivative of `g` at the witness point sends the direction `v` to `-1`. -/
theorem gN_direction :
    (detDiff (normalize (J_H witnessP point))).comp
      (ContinuousLinearMap.comp normalize (J_D witnessP point)) v = -1 := by
  refine (comp_apply_det (detDiff (normalize (J_H witnessP point)))
    (ContinuousLinearMap.comp normalize (J_D witnessP point)) v).trans ?_
  rw [_root_.ContinuousLinearMap.comp_apply, normalize_apply (J_H witnessP point),
    normalized_witness, det_derivative_D, normalized_pivot]
  exact contracted_derivative

theorem criticalA_range :
    (criticalL.prod ((detDiff (normalize (J_H witnessP point))).comp
      (ContinuousLinearMap.comp normalize (J_D witnessP point)))).range = ⊤ :=
  prod_range_top criticalL ((detDiff (normalize (J_H witnessP point))).comp
      (ContinuousLinearMap.comp normalize (J_D witnessP point)))
    criticalL_right_inverse criticalL_kernel gN_direction

theorem critical_dim_lower :
    (14 : ℝ≥0∞) ≤ dimH (circuit witnessP '' critical witnessP) := by
  have hf : HasStrictFDerivAt (circuit witnessP)
      (fderiv ℝ (circuit witnessP) point) point := by
    have h := circuit_strict witnessP point
    exact h.congr_fderiv h.hasFDerivAt.fderiv.symm
  have hT : HasStrictFDerivAt criticalT
      (criticalL.prod ((detDiff (normalize (J_H witnessP point))).comp
        (ContinuousLinearMap.comp normalize (J_D witnessP point)))) point := by
    change HasStrictFDerivAt (fun α => (Q (circuit witnessP α), g α))
      (criticalL.prod ((detDiff (normalize (J_H witnessP point))).comp
        (ContinuousLinearMap.comp normalize (J_D witnessP point)))) point
    exact (Q.hasStrictFDerivAt.comp point hf).prodMk (gN_strict point)
  have hA : (criticalL.prod ((detDiff (normalize (J_H witnessP point))).comp
      (ContinuousLinearMap.comp normalize (J_D witnessP point)))).range = ⊤ :=
    criticalA_range
  have hr : Set.range criticalT ∈ nhds (criticalT point) := by
    rw [← hT.map_nhds_eq_of_surj hA]
    simpa -implicitDefEqProofs only [Set.image_univ] using
      (Filter.image_mem_map (m := criticalT) (Filter.univ_mem (f := nhds point)))
  have ho : {y : Fin 14 → ℝ | (y,0) ∈ Set.range criticalT} ∈
      nhds (Q (circuit witnessP point)) := by
    have hc : Continuous (fun y : Fin 14 → ℝ => (y,(0 : ℝ))) :=
      continuous_id.prodMk continuous_const
    exact hc.continuousAt.preimage_mem_nhds
      (by simpa -implicitDefEqProofs only [criticalT, g_point] using hr)
  have hs : {y : Fin 14 → ℝ | (y,0) ∈ Set.range criticalT} ⊆
      Q '' (circuit witnessP '' critical witnessP) := by
    rintro y ⟨α,hα⟩
    refine ⟨circuit witnessP α, ⟨α, ?_, rfl⟩, congrArg Prod.fst hα⟩
    rw [critical_eq_det_zero]
    exact (g_zero_iff α).mp (congrArg Prod.snd hα)
  obtain ⟨O,hO,hopen,hpoint⟩ := mem_nhds_iff.mp ho
  have hd := Real.dimH_of_mem_nhds (hopen.mem_nhds hpoint)
  simp -implicitDefEqProofs only [Module.finrank_pi, Fintype.card_fin,
    Nat.cast_ofNat] at hd
  exact hd.symm.le.trans ((dimH_mono (hO.trans hs)).trans (Q.lipschitzWith.dimH_image_le _))

theorem full_rank_ae :
    ∀ᵐ α ∂(volume : Measure Param), derivativeRank witnessP α = 15 := by
  have hn : ∃ a, g a ≠ 0 := by
    by_contra! h
    have he : g = fun _ => 0 := funext h
    have hd : (detDiff (normalize (J_H witnessP point))).comp
        (ContinuousLinearMap.comp normalize (J_D witnessP point)) = 0 :=
      (gN_strict point).hasFDerivAt.unique
        (by rw [he]; exact hasFDerivAt_const (0 : ℝ) point)
    have hv : (-1 : ℝ) = 0 := gN_direction.symm.trans
      (eval_of_eq_zero ((detDiff (normalize (J_H witnessP point))).comp
        (ContinuousLinearMap.comp normalize (J_D witnessP point))) hd v)
    norm_num at hv
  obtain ⟨a,ha⟩ := hn
  filter_upwards [D5.S3.Analytic.NullSets.AnalyticZeroSetNull.ae_ne_zero_of_analytic
    g_analytic ha] with α hα
  rw [derivative_rank]
  simpa -implicitDefEqProofs only [Fintype.card_fin] using
    Matrix.rank_of_det_ne_zero (mt (g_zero_iff α).mpr hα)

theorem result : ¬ claim := by
  intro h
  have hu := h witnessP full_rank_ae
  have hb := critical_dim_lower.trans hu
  norm_num at hb

end PauliRotationLight
