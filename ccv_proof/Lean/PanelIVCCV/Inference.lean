import PanelIVCCV.BlockAsymptotics

/-!
# Anderson--Rubin and strong-IV Wald inference for shock-block panel IV

The primitive triangular-array results permit row-specific laws.  This module
also gives their constant-law specialization, which composes directly with the
Slutsky and portmanteau theorems already proved in `ContinuousCCV.Asymptotics`.
The AR result has no first-stage assumption.  Wald results below make every
additional relevance and residual-replacement requirement explicit.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open scoped BigOperators ENNReal NNReal Real Topology

namespace ContinuousCCV.PanelIV

section ResidualizedDesign

variable (I Area Time : ℕ → Type _)
variable [∀ n, Fintype (I n)] [∀ n, Fintype (Area n)] [∀ n, Fintype (Time n)]
variable {Ω : Type _}

/--
Area score constructed from exposures, outcomes, and treatment that have all
been residualized by the same fixed FWL operator.
-/
def residualizedARBlockArray
    (Ltilde : (n : ℕ) → I n → Area n → Time n → ℝ)
    (ε : (n : ℕ) → Ω → Area n → Time n → ℝ)
    (Ytilde Dtilde : (n : ℕ) → I n → ℝ) (β₀ : ℝ)
    (n : ℕ) (b : Area n) (ω : Ω) : ℝ :=
  blockScore (Ltilde n) (ε n ω) (arResidual (Ytilde n) (Dtilde n) β₀) b

/-- The residualized AR score is the total of its complete-path area scores. -/
def residualizedARScore
    (Ltilde : (n : ℕ) → I n → Area n → Time n → ℝ)
    (ε : (n : ℕ) → Ω → Area n → Time n → ℝ)
    (Ytilde Dtilde : (n : ℕ) → I n → ℝ) (β₀ : ℝ)
    (n : ℕ) (ω : Ω) : ℝ :=
  totalScore Area (residualizedARBlockArray I Area Time Ltilde ε Ytilde Dtilde β₀) n ω

/-- Feasible AR variance: the sum of squared complete-path area scores. -/
def residualizedARVarianceHat
    (Ltilde : (n : ℕ) → I n → Area n → Time n → ℝ)
    (ε : (n : ℕ) → Ω → Area n → Time n → ℝ)
    (Ytilde Dtilde : (n : ℕ) → I n → ℝ) (β₀ : ℝ)
    (n : ℕ) (ω : Ω) : ℝ :=
  varianceHat Area (residualizedARBlockArray I Area Time Ltilde ε Ytilde Dtilde β₀) n ω

/-- Feasible AR statistic `T_n(β₀) / sqrt(Vhat_n(β₀))`. -/
def residualizedARStatistic
    (Ltilde : (n : ℕ) → I n → Area n → Time n → ℝ)
    (ε : (n : ℕ) → Ω → Area n → Time n → ℝ)
    (Ytilde Dtilde : (n : ℕ) → I n → ℝ) (β₀ : ℝ)
    (n : ℕ) (ω : Ω) : ℝ :=
  residualizedARScore I Area Time Ltilde ε Ytilde Dtilde β₀ n ω /
    Real.sqrt (residualizedARVarianceHat I Area Time Ltilde ε Ytilde Dtilde β₀ n ω)

/-- AR inversion at row `n` and realization `ω`. -/
def arConfidenceSet
    (Ltilde : (n : ℕ) → I n → Area n → Time n → ℝ)
    (ε : (n : ℕ) → Ω → Area n → Time n → ℝ)
    (Ytilde Dtilde : (n : ℕ) → I n → ℝ) (z : ℝ)
    (n : ℕ) (ω : Ω) : Set ℝ :=
  {β₀ | |residualizedARStatistic I Area Time Ltilde ε Ytilde Dtilde β₀ n ω| ≤ z}

/-- Membership in the AR confidence set is the symmetric studentized event. -/
theorem mem_arConfidenceSet_iff
    (Ltilde : (n : ℕ) → I n → Area n → Time n → ℝ)
    (ε : (n : ℕ) → Ω → Area n → Time n → ℝ)
    (Ytilde Dtilde : (n : ℕ) → I n → ℝ) (z β₀ : ℝ)
    (n : ℕ) (ω : Ω) :
    β₀ ∈ arConfidenceSet I Area Time Ltilde ε Ytilde Dtilde z n ω ↔
      residualizedARStatistic I Area Time Ltilde ε Ytilde Dtilde β₀ n ω ∈
        Set.Icc (-z) z := by
  simp [arConfidenceSet, abs_le]

end ResidualizedDesign

section FixedLawStudentization

variable {Ω Ωlim : Type _} [MeasurableSpace Ω] [MeasurableSpace Ωlim]
variable {P : Measure Ω} {Plim : Measure Ωlim}
variable [IsProbabilityMeasure P] [IsProbabilityMeasure Plim]
variable (Area : ℕ → Type _) [∀ n, Fintype (Area n)]
variable (X : (n : ℕ) → Area n → Ω → ℝ)

/-- Algebraic factorization of feasible studentization by the inverse-SE ratio. -/
theorem totalScore_div_sqrt_varianceHat_eq_normalized_mul_inverseSE
    (hV : ∀ n, 0 < totalVariance Area X (fun _ : ℕ => P) n)
    (n : ℕ) (ω : Ω) :
    totalScore Area X n ω / Real.sqrt (varianceHat Area X n ω) =
      normalizedTotalScore Area X (fun _ : ℕ => P) n ω *
        inverseSERatio Area X (fun _ : ℕ => P) n ω := by
  have hsV : Real.sqrt (totalVariance Area X (fun _ : ℕ => P) n) ≠ 0 :=
    (Real.sqrt_pos.mpr (hV n)).ne'
  by_cases hsH : Real.sqrt (varianceHat Area X n ω) = 0
  · simp [inverseSERatio, hsH]
  · dsimp [normalizedTotalScore, inverseSERatio]
    field_simp [hsV, hsH]

/--
Feasible block-studentized asymptotic normality under the primitive array
conditions.  This specializes the row laws to a common `P`, then reuses the
existing ContinuousCCV Slutsky theorem.
-/
theorem blockStudentized_tendstoInDistribution_gaussian
    (Z : Ωlim → ℝ) (hZ : HasLaw Z (gaussianReal 0 1) Plim)
    (h : BlockTriangularArrayAssumptions Area (fun _ : ℕ => P) X) :
    TendstoInDistribution
      (fun n ω => totalScore Area X n ω / Real.sqrt (varianceHat Area X n ω))
      atTop Z (fun _ : ℕ => P) Plim := by
  have hCLT := blockScore_tendstoInDistribution_gaussian
    Area (fun _ : ℕ => P) X Z hZ h
  have hSErow := inverseSERatio_tendstoInMeasure_one
    Area (fun _ : ℕ => P) X h
  have hSE : TendstoInMeasure P
      (inverseSERatio Area X (fun _ : ℕ => P)) atTop (fun _ => (1 : ℝ)) :=
    tendstoInRowMeasure_const_iff.mp hSErow
  have hSEmeas (n : ℕ) :
      AEMeasurable (inverseSERatio Area X (fun _ : ℕ => P) n) P := by
    have hv : AEMeasurable (fun ω => varianceHat Area X n ω) P := by
      exact Finset.aemeasurable_fun_sum Finset.univ
        (fun b _ => (h.aemeasurable n b).pow_const 2)
    exact aemeasurable_const.div hv.sqrt
  exact Asymptotics.studentized_tendstoInDistribution_of_clt_and_se_inv_consistency
    (normalizedTotalScore Area X (fun _ : ℕ => P))
    (inverseSERatio Area X (fun _ : ℕ => P))
    (fun n ω => totalScore Area X n ω / Real.sqrt (varianceHat Area X n ω))
    Z hCLT hSE hSEmeas
    (fun n => Filter.Eventually.of_forall fun ω =>
      totalScore_div_sqrt_varianceHat_eq_normalized_mul_inverseSE
        Area X h.totalVariance_pos n ω)

end FixedLawStudentization

section ARInference

variable (I Area Time : ℕ → Type _)
variable [∀ n, Fintype (I n)] [∀ n, Fintype (Area n)] [∀ n, Fintype (Time n)]
variable {Ω Ωlim : Type _} [MeasurableSpace Ω] [MeasurableSpace Ωlim]
variable {P : Measure Ω} {Plim : Measure Ωlim}
variable [IsProbabilityMeasure P] [IsProbabilityMeasure Plim]

/--
Residualized shock-block AR statistic is asymptotically standard normal.  No
first-stage relevance or denominator condition appears in this theorem.
-/
theorem residualizedAR_tendstoInDistribution_gaussian
    (Ltilde : (n : ℕ) → I n → Area n → Time n → ℝ)
    (ε : (n : ℕ) → Ω → Area n → Time n → ℝ)
    (Ytilde Dtilde : (n : ℕ) → I n → ℝ) (β₀ : ℝ)
    (Z : Ωlim → ℝ) (hZ : HasLaw Z (gaussianReal 0 1) Plim)
    (h : BlockTriangularArrayAssumptions Area (fun _ : ℕ => P)
      (residualizedARBlockArray I Area Time Ltilde ε Ytilde Dtilde β₀)) :
    TendstoInDistribution
      (residualizedARStatistic I Area Time Ltilde ε Ytilde Dtilde β₀)
      atTop Z (fun _ : ℕ => P) Plim := by
  exact blockStudentized_tendstoInDistribution_gaussian Area
    (residualizedARBlockArray I Area Time Ltilde ε Ytilde Dtilde β₀) Z hZ h

/--
AR confidence-set coverage follows from the existing portmanteau interval
theorem and does not require a strong first stage.
-/
theorem arConfidenceSet_coverage_tendsto_to_nominal
    (Ltilde : (n : ℕ) → I n → Area n → Time n → ℝ)
    (ε : (n : ℕ) → Ω → Area n → Time n → ℝ)
    (Ytilde Dtilde : (n : ℕ) → I n → ℝ) (β : ℝ)
    (Z : Ωlim → ℝ) (z : ℝ) (target : NNReal)
    (hZ : HasLaw Z (gaussianReal 0 1) Plim)
    (h : BlockTriangularArrayAssumptions Area (fun _ : ℕ => P)
      (residualizedARBlockArray I Area Time Ltilde ε Ytilde Dtilde β))
    (hfrontier : (Plim.map Z) (frontier (Set.Icc (-z) z)) = 0)
    (hlimit : ((Plim.map Z) (Set.Icc (-z) z)).toNNReal = target) :
    Tendsto
      (fun n => ((P.map
        (residualizedARStatistic I Area Time Ltilde ε Ytilde Dtilde β n))
          (Set.Icc (-z) z)).toNNReal)
      atTop (nhds target) := by
  exact Asymptotics.interval_coverage_tendsto_to_nominal_of_tendstoInDistribution
    (residualizedARStatistic I Area Time Ltilde ε Ytilde Dtilde β)
    Z z target
    (residualizedAR_tendstoInDistribution_gaussian I Area Time
      Ltilde ε Ytilde Dtilde β Z hZ h)
    hfrontier hlimit

end ARInference

section WaldAlgebra

variable {I Area Time : Type _} [Fintype I] [Fintype Area] [Fintype Time]

/-- Exact just-identified identity `βhat - β = T(β)/(Z'D)`. -/
theorem justIDBetaHat_sub_eq_arScore_div
    (L : I → Area → Time → ℝ) (ε : Area → Time → ℝ)
    (d y : I → ℝ) (β : ℝ) (hDen : dot (instrument L ε) d ≠ 0) :
    justIDBetaHat (instrument L ε) d y - β =
      arScore L ε y d β / dot (instrument L ε) d := by
  exact justIDBetaHat_sub (instrument L ε) d y β hDen

/-- Complete-path first-stage loading `Q_b`. -/
def blockFirstStage
    (L : I → Area → Time → ℝ) (ε : Area → Time → ℝ)
    (d : I → ℝ) (b : Area) : ℝ :=
  blockScore L ε d b

/-- Exact residual-replacement identity at every area block. -/
theorem blockScore_residual_replacement
    (L : I → Area → Time → ℝ) (ε : Area → Time → ℝ)
    (y d : I → ℝ) (βhat β : ℝ) (b : Area) :
    blockScore L ε (arResidual y d βhat) b =
      blockScore L ε (arResidual y d β) b -
        (βhat - β) * blockFirstStage L ε d b := by
  classical
  unfold blockFirstStage blockScore shockLoading arResidual
  have hinner (t : Time) :
      (∑ i : I, L i b t * (y i - βhat * d i)) =
        (∑ i : I, L i b t * (y i - β * d i)) -
          (βhat - β) * ∑ i : I, L i b t * d i := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  calc
    (∑ t : Time, ε b t * ∑ i : I, L i b t * (y i - βhat * d i)) =
        ∑ t : Time, ε b t *
          ((∑ i : I, L i b t * (y i - β * d i)) -
            (βhat - β) * ∑ i : I, L i b t * d i) := by
              apply Finset.sum_congr rfl
              intro t _
              rw [hinner t]
    _ = ∑ t : Time,
          (ε b t * (∑ i : I, L i b t * (y i - β * d i)) -
            (βhat - β) * (ε b t * ∑ i : I, L i b t * d i)) := by
              apply Finset.sum_congr rfl
              intro t _
              ring
    _ = (∑ t : Time, ε b t * ∑ i : I, L i b t * (y i - β * d i)) -
          (βhat - β) * ∑ t : Time, ε b t * ∑ i : I, L i b t * d i := by
            rw [Finset.sum_sub_distrib, Finset.mul_sum]

/-- Exact plug-in variance expansion generated by residual replacement. -/
theorem blockScoreVarianceHat_replacement_expansion
    (L : I → Area → Time → ℝ) (ε : Area → Time → ℝ)
    (y d : I → ℝ) (βhat β : ℝ) :
    blockScoreVarianceHat L ε y d βhat - blockScoreVarianceHat L ε y d β =
      -2 * (βhat - β) *
          (∑ b : Area, blockScore L ε (arResidual y d β) b *
            blockFirstStage L ε d b) +
        (βhat - β)^2 * ∑ b : Area, (blockFirstStage L ε d b)^2 := by
  classical
  unfold blockScoreVarianceHat
  rw [← Finset.sum_sub_distrib]
  simp_rw [blockScore_residual_replacement L ε y d βhat β]
  calc
    (∑ b : Area, ((blockScore L ε (arResidual y d β) b -
          (βhat - β) * blockFirstStage L ε d b)^2 -
            blockScore L ε (arResidual y d β) b ^ 2)) =
        ∑ b : Area,
          (-2 * (βhat - β) *
              (blockScore L ε (arResidual y d β) b * blockFirstStage L ε d b) +
            (βhat - β)^2 * (blockFirstStage L ε d b)^2) := by
              apply Finset.sum_congr rfl
              intro b _
              ring
    _ = -2 * (βhat - β) *
          (∑ b : Area, blockScore L ε (arResidual y d β) b *
            blockFirstStage L ε d b) +
        (βhat - β)^2 * ∑ b : Area, (blockFirstStage L ε d b)^2 := by
          rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]

end WaldAlgebra

section WaldAsymptotics

variable {Ω : Type _} [MeasurableSpace Ω]
variable (Area : ℕ → Type _) [∀ n, Fintype (Area n)]
variable (P : ℕ → Measure Ω)

/-- The nonpositive first-stage event has probability tending to zero. -/
def PositiveWithProbabilityTendingOne (denominator : ℕ → Ω → ℝ) : Prop :=
  Tendsto (fun n => P n {ω | denominator n ω ≤ 0}) atTop (nhds 0)

/-- Plug-in block variance after replacing the true residual by the fitted residual. -/
def replacementVarianceHat
    (X Q : (n : ℕ) → Area n → Ω → ℝ)
    (βhat : ℕ → Ω → ℝ) (β : ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  ∑ b : Area n, (X n b ω - (βhat n ω - β) * Q n b ω)^2

/--
The explicit residual-replacement rate
`(βhat-β)^2 Σ_b Q_b^2 / V_n`.
-/
def residualReplacementRate
    (X Q : (n : ℕ) → Area n → Ω → ℝ)
    (βhat : ℕ → Ω → ℝ) (β : ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  (βhat n ω - β)^2 * (∑ b : Area n, (Q n b ω)^2) /
    totalVariance Area X P n

/-- Inverse plug-in SE multiplier `sqrt(V_n) / sqrt(Vhat_n(βhat))`. -/
def replacementInverseSERatio
    (X Q : (n : ℕ) → Area n → Ω → ℝ)
    (βhat : ℕ → Ω → ℝ) (β : ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  Real.sqrt (totalVariance Area X P n) /
    Real.sqrt (replacementVarianceHat Area X Q βhat β n ω)

/-- Wald coefficient standard error using the plug-in block variance. -/
def strongIVCoefficientSE
    (X Q : (n : ℕ) → Area n → Ω → ℝ)
    (βhat denominator : ℕ → Ω → ℝ) (β : ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  Real.sqrt (replacementVarianceHat Area X Q βhat β n ω) /
    |denominator n ω|

/-- Strong-IV Wald statistic based on the plug-in shock-block standard error. -/
def strongIVWaldStatistic
    (X Q : (n : ℕ) → Area n → Ω → ℝ)
    (βhat denominator : ℕ → Ω → ℝ) (β : ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  (βhat n ω - β) /
    strongIVCoefficientSE Area X Q βhat denominator β n ω

/--
Extra assumptions used only for strong-IV Wald inference.  AR inference above
does not depend on this structure.
-/
structure StrongIVWaldAssumptions
    (X Q : (n : ℕ) → Area n → Ω → ℝ)
    (βhat denominator : ℕ → Ω → ℝ) (β : ℝ) : Prop where
  denominator_positive : PositiveWithProbabilityTendingOne P denominator
  coefficient_consistent : TendstoInRowMeasure P βhat β
  residual_replacement_rate : TendstoInRowMeasure P
    (residualReplacementRate Area P X Q βhat β) 0

/-- Cauchy-Schwarz inequality for finite sums: (∑ a_i * b_i)^2 ≤ (∑ a_i^2) * (∑ b_i^2). -/
private lemma cauchy_schwarz_sum {ι : Type _} [Fintype ι] (a b : ι → ℝ) :
    (∑ i : ι, a i * b i)^2 ≤ (∑ i : ι, a i ^ 2) * (∑ i : ι, b i ^ 2) := by
  classical
  have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset ι) a b
  simpa using h

/-- The explicit residual-replacement rate makes the plug-in block variance ratio-consistent. -/
theorem replacementVarianceHat_div_totalVariance_tendstoInMeasure_one
    [∀ n, IsProbabilityMeasure (P n)]
    (X Q : (n : ℕ) → Area n → Ω → ℝ)
    (βhat : ℕ → Ω → ℝ) (β : ℝ)
    (h : BlockTriangularArrayAssumptions Area P X)
    (hrate : TendstoInRowMeasure P
      (residualReplacementRate Area P X Q βhat β) 0) :
    TendstoInRowMeasure P
      (fun n ω => replacementVarianceHat Area X Q βhat β n ω /
        totalVariance Area X P n) 1 := by
  set V : ℕ → ℝ := fun n => totalVariance Area X P n
  have hVpos : ∀ n, 0 < V n := h.totalVariance_pos
  have hVpos' (n : ℕ) : V n ≠ 0 := (hVpos n).ne'
  set A := fun n ω => varianceHat Area X n ω / V n
  set B := fun n ω => (βhat n ω - β) * (∑ b : Area n, X n b ω * Q n b ω) / V n
  set C := fun n ω => residualReplacementRate Area P X Q βhat β n ω
  -- Algebraic identity: replacementVarianceHat / V = A - 2*B + C
  have hR : ∀ n ω, replacementVarianceHat Area X Q βhat β n ω / V n = A n ω - 2 * B n ω + C n ω := by
    intro n ω
    dsimp [replacementVarianceHat, A, B, C, residualReplacementRate, V, varianceHat]
    have hexpand : (∑ b : Area n, (X n b ω - (βhat n ω - β) * Q n b ω) ^ 2) =
        (∑ b : Area n, (X n b ω) ^ 2) - 2 * (βhat n ω - β) * (∑ b : Area n, X n b ω * Q n b ω) +
        (βhat n ω - β) ^ 2 * (∑ b : Area n, (Q n b ω) ^ 2) := by
      calc
        (∑ b : Area n, (X n b ω - (βhat n ω - β) * Q n b ω) ^ 2)
            = (∑ b : Area n, ((X n b ω) ^ 2 - 2 * (βhat n ω - β) * (X n b ω * Q n b ω) +
                (βhat n ω - β) ^ 2 * (Q n b ω) ^ 2)) := by
              refine Finset.sum_congr rfl fun b _ => ?_
              ring
        _ = (∑ b : Area n, (X n b ω) ^ 2) - (∑ b : Area n, 2 * (βhat n ω - β) * (X n b ω * Q n b ω)) +
            (∑ b : Area n, (βhat n ω - β) ^ 2 * (Q n b ω) ^ 2) := by
          simp [Finset.sum_add_distrib, Finset.sum_sub_distrib]
        _ = (∑ b : Area n, (X n b ω) ^ 2) - 2 * (βhat n ω - β) * (∑ b : Area n, X n b ω * Q n b ω) +
            (βhat n ω - β) ^ 2 * (∑ b : Area n, (Q n b ω) ^ 2) := by
          simp [Finset.mul_sum, mul_assoc]
    rw [hexpand]
    field_simp [hVpos' n]
  -- Cauchy-Schwarz: |∑ X*Q| ≤ sqrt(∑ X^2) * sqrt(∑ Q^2)
  have h_cauchy_schwarz (n : ℕ) (ω : Ω) :
      |∑ b : Area n, X n b ω * Q n b ω| ≤
        Real.sqrt (∑ b : Area n, (X n b ω) ^ 2) * Real.sqrt (∑ b : Area n, (Q n b ω) ^ 2) := by
    have h_cs : (∑ b : Area n, X n b ω * Q n b ω)^2 ≤
        (∑ b : Area n, (X n b ω) ^ 2) * (∑ b : Area n, (Q n b ω) ^ 2) :=
      cauchy_schwarz_sum (fun b => X n b ω) (fun b => Q n b ω)
    have hsumX_nonneg : 0 ≤ ∑ b : Area n, (X n b ω) ^ 2 :=
      Finset.sum_nonneg fun b _ => pow_two_nonneg _
    have hsumQ_nonneg : 0 ≤ ∑ b : Area n, (Q n b ω) ^ 2 :=
      Finset.sum_nonneg fun b _ => pow_two_nonneg _
    calc
      |∑ b : Area n, X n b ω * Q n b ω|
          = Real.sqrt ((∑ b : Area n, X n b ω * Q n b ω) ^ 2) := by
            rw [Real.sqrt_sq_eq_abs]
      _ ≤ Real.sqrt ((∑ b : Area n, (X n b ω) ^ 2) * (∑ b : Area n, (Q n b ω) ^ 2)) :=
        Real.sqrt_le_sqrt h_cs
      _ = Real.sqrt (∑ b : Area n, (X n b ω) ^ 2) * Real.sqrt (∑ b : Area n, (Q n b ω) ^ 2) := by
        rw [Real.sqrt_mul hsumX_nonneg]
  -- Bound: |B| ≤ sqrt(A) * sqrt(C) using Cauchy-Schwarz
  have hB_bound (n : ℕ) (ω : Ω) : |B n ω| ≤ Real.sqrt (A n ω) * Real.sqrt (C n ω) := by
    dsimp [B, A, C, residualReplacementRate, varianceHat]
    have hVpos_n : 0 < V n := hVpos n
    rw [abs_div, abs_of_pos hVpos_n, abs_mul]
    -- LHS: |βhat-β| * |∑ X*Q| / V
    -- RHS: sqrt(∑ X^2 / V) * sqrt((βhat-β)^2 * ∑ Q^2 / V)
    have hsumX_nonneg : 0 ≤ ∑ b : Area n, (X n b ω) ^ 2 :=
      Finset.sum_nonneg fun b _ => pow_two_nonneg _
    have hsumQ_nonneg : 0 ≤ ∑ b : Area n, (Q n b ω) ^ 2 :=
      Finset.sum_nonneg fun b _ => pow_two_nonneg _
    have hV_nonneg : 0 ≤ V n := by positivity
    have hd_sq_nonneg : 0 ≤ (βhat n ω - β) ^ 2 := pow_two_nonneg _
    have hRHS_eq : Real.sqrt ((∑ b : Area n, (X n b ω) ^ 2) / V n) *
        Real.sqrt (((βhat n ω - β) ^ 2 * (∑ b : Area n, (Q n b ω) ^ 2)) / V n) =
        |βhat n ω - β| * Real.sqrt (∑ b : Area n, (X n b ω) ^ 2) *
        Real.sqrt (∑ b : Area n, (Q n b ω) ^ 2) / V n := by
      calc
        Real.sqrt ((∑ b : Area n, (X n b ω) ^ 2) / V n) *
            Real.sqrt (((βhat n ω - β) ^ 2 * (∑ b : Area n, (Q n b ω) ^ 2)) / V n)
            = Real.sqrt (((∑ b : Area n, (X n b ω) ^ 2) / V n) *
                (((βhat n ω - β) ^ 2 * (∑ b : Area n, (Q n b ω) ^ 2)) / V n)) := by
              rw [Real.sqrt_mul (div_nonneg hsumX_nonneg hV_nonneg)]
        _ = Real.sqrt ((βhat n ω - β) ^ 2 * (∑ b : Area n, (X n b ω) ^ 2) *
            (∑ b : Area n, (Q n b ω) ^ 2) / (V n ^ 2)) := by ring
        _ = Real.sqrt ((βhat n ω - β) ^ 2 * ((∑ b : Area n, (X n b ω) ^ 2) *
            (∑ b : Area n, (Q n b ω) ^ 2)) / (V n ^ 2)) := by ring
        _ = Real.sqrt ((βhat n ω - β) ^ 2) *
            Real.sqrt ((∑ b : Area n, (X n b ω) ^ 2) * (∑ b : Area n, (Q n b ω) ^ 2)) /
            Real.sqrt ((V n) ^ 2) := by
          rw [Real.sqrt_div (mul_nonneg hd_sq_nonneg (mul_nonneg hsumX_nonneg hsumQ_nonneg)),
            Real.sqrt_mul hd_sq_nonneg]
        _ = |βhat n ω - β| * Real.sqrt ((∑ b : Area n, (X n b ω) ^ 2) *
            (∑ b : Area n, (Q n b ω) ^ 2)) / |V n| := by
          rw [Real.sqrt_sq_eq_abs, Real.sqrt_sq_eq_abs]
        _ = |βhat n ω - β| * Real.sqrt ((∑ b : Area n, (X n b ω) ^ 2) *
            (∑ b : Area n, (Q n b ω) ^ 2)) / V n := by rw [abs_of_pos hVpos_n]
        _ = |βhat n ω - β| * (Real.sqrt (∑ b : Area n, (X n b ω) ^ 2) *
            Real.sqrt (∑ b : Area n, (Q n b ω) ^ 2)) / V n := by
          rw [Real.sqrt_mul hsumX_nonneg]
        _ = |βhat n ω - β| * Real.sqrt (∑ b : Area n, (X n b ω) ^ 2) *
            Real.sqrt (∑ b : Area n, (Q n b ω) ^ 2) / V n := by ring
    rw [hRHS_eq]
    apply div_le_div_of_nonneg_right _ hVpos_n.le
    simpa [mul_assoc] using mul_le_mul_of_nonneg_left
      (h_cauchy_schwarz n ω) (abs_nonneg (βhat n ω - β))
  -- Convergence of A to 1
  have hA : TendstoInRowMeasure P A 1 :=
    varianceHat_div_totalVariance_tendstoInMeasure_one Area P X h
  -- Convergence of C to 0 (given)
  have hC : TendstoInRowMeasure P C 0 := hrate
  -- sqrt(A) → sqrt(1) = 1
  have h_sqrtA : TendstoInRowMeasure P (fun n ω => Real.sqrt (A n ω)) 1 := by
    simpa [Real.sqrt_one] using
      hA.continuousAt_comp Real.sqrt Real.continuous_sqrt.continuousAt
  -- sqrt(C) → sqrt(0) = 0
  have h_sqrtC : TendstoInRowMeasure P (fun n ω => Real.sqrt (C n ω)) 0 := by
    simpa [Real.sqrt_zero] using
      hC.continuousAt_comp Real.sqrt Real.continuous_sqrt.continuousAt
  -- sqrt(A) * sqrt(C) → 1 * 0 = 0
  have h_upper : TendstoInRowMeasure P
      (fun n ω => Real.sqrt (A n ω) * Real.sqrt (C n ω)) 0 := by
    simpa [mul_zero] using
      h_sqrtA.continuousAt_comp₂ h_sqrtC
        (fun (x : ℝ × ℝ) => x.1 * x.2) continuous_mul.continuousAt
  -- B → 0 by the sandwich theorem
  have hB : TendstoInRowMeasure P B 0 :=
    TendstoInRowMeasure.of_abs_sub_le_zero h_upper
      (fun n ω => mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
      (fun n ω => by
        simpa [sub_zero] using hB_bound n ω)
  -- -2*B → 0
  have h_neg2B : TendstoInRowMeasure P (fun n ω => (-2 : ℝ) * B n ω) 0 := by
    have h_cont : ContinuousAt (fun x : ℝ => (-2 : ℝ) * x) 0 :=
      continuousAt_const.mul continuousAt_id
    simpa using hB.continuousAt_comp (fun x => (-2 : ℝ) * x) h_cont
  -- A + (-2*B) → 1 + 0 = 1
  have h_A_plus_neg2B : TendstoInRowMeasure P
      (fun n ω => A n ω + (-2 : ℝ) * B n ω) 1 := by
    simpa [add_zero] using
      hA.continuousAt_comp₂ h_neg2B (fun (x : ℝ × ℝ) => x.1 + x.2) continuous_add.continuousAt
  -- (A + (-2*B)) + C → 1 + 0 = 1
  have h_final : TendstoInRowMeasure P
      (fun n ω => (A n ω + (-2 : ℝ) * B n ω) + C n ω) 1 := by
    simpa [add_zero] using
      h_A_plus_neg2B.continuousAt_comp₂ hC (fun (x : ℝ × ℝ) => x.1 + x.2) continuous_add.continuousAt
  -- Rewrite: (A + (-2*B)) + C = A - 2*B + C, then convert to replacementVarianceHat / V
  have h_simp : (fun n ω => (A n ω + (-2 : ℝ) * B n ω) + C n ω) =
      (fun n ω => replacementVarianceHat Area X Q βhat β n ω / V n) := by
    ext n ω
    calc
      A n ω + (-2 : ℝ) * B n ω + C n ω = A n ω - 2 * B n ω + C n ω := by
        ring
      _ = replacementVarianceHat Area X Q βhat β n ω / V n := (hR n ω).symm
  rw [h_simp] at h_final
  simpa [V] using h_final

/-- The inverse plug-in standard-error multiplier is consistent. -/
theorem replacementInverseSERatio_tendstoInMeasure_one
    [∀ n, IsProbabilityMeasure (P n)]
    (X Q : (n : ℕ) → Area n → Ω → ℝ)
    (βhat : ℕ → Ω → ℝ) (β : ℝ)
    (h : BlockTriangularArrayAssumptions Area P X)
    (hrate : TendstoInRowMeasure P
      (residualReplacementRate Area P X Q βhat β) 0) :
    TendstoInRowMeasure P
      (replacementInverseSERatio Area P X Q βhat β) 1 := by
  let g : ℝ → ℝ := fun x => 1 / Real.sqrt x
  have hg : ContinuousAt g 1 := by
    exact continuousAt_const.div continuousAt_id.sqrt (by norm_num)
  have hc :=
    (replacementVarianceHat_div_totalVariance_tendstoInMeasure_one
      Area P X Q βhat β h hrate).continuousAt_comp g hg
  have heq (n : ℕ) (ω : Ω) :
      g (replacementVarianceHat Area X Q βhat β n ω /
        totalVariance Area X P n) =
      replacementInverseSERatio Area P X Q βhat β n ω := by
    have hV := h.totalVariance_pos n
    have hVH : 0 ≤ replacementVarianceHat Area X Q βhat β n ω := by
      exact Finset.sum_nonneg fun _ _ => sq_nonneg _
    dsimp [g, replacementInverseSERatio]
    rw [Real.sqrt_div hVH]
    by_cases hz : Real.sqrt (replacementVarianceHat Area X Q βhat β n ω) = 0
    · simp [hz]
    · field_simp [hz, (Real.sqrt_pos.mpr hV).ne']
  convert hc using 1
  · funext n ω
    exact (heq n ω).symm
  · simp [g]

/-- On a positive first stage, the Wald statistic equals the plug-in score statistic exactly. -/
theorem strongIVWaldStatistic_eq_score_of_denominator_pos
    (X Q : (n : ℕ) → Area n → Ω → ℝ)
    (βhat denominator : ℕ → Ω → ℝ) (β : ℝ)
    (hlinear : ∀ n ω, βhat n ω - β =
      totalScore Area X n ω / denominator n ω)
    (n : ℕ) (ω : Ω) (hden : 0 < denominator n ω) :
    strongIVWaldStatistic Area X Q βhat denominator β n ω =
      totalScore Area X n ω /
        Real.sqrt (replacementVarianceHat Area X Q βhat β n ω) := by
  rw [strongIVWaldStatistic, strongIVCoefficientSE, hlinear n ω,
    abs_of_pos hden]
  by_cases hs : Real.sqrt (replacementVarianceHat Area X Q βhat β n ω) = 0
  · simp [hs]
  · field_simp [hs, hden.ne']

section FixedLawWald

variable {Ωlim : Type _} [MeasurableSpace Ωlim]
variable {Pfixed : Measure Ω} {Plim : Measure Ωlim}
variable [IsProbabilityMeasure Pfixed] [IsProbabilityMeasure Plim]

/--
Strong-IV Wald asymptotic normality.  Unlike AR inference, this theorem requires
positive first-stage probability, coefficient consistency, and the explicit
residual-replacement rate through `StrongIVWaldAssumptions`.
-/
theorem strongIVWald_tendstoInDistribution_gaussian
    (X Q : (n : ℕ) → Area n → Ω → ℝ)
    (βhat denominator : ℕ → Ω → ℝ) (β : ℝ)
    (Z : Ωlim → ℝ) (hZ : HasLaw Z (gaussianReal 0 1) Plim)
    (h : BlockTriangularArrayAssumptions Area (fun _ : ℕ => Pfixed) X)
    (hstrong : StrongIVWaldAssumptions Area (fun _ : ℕ => Pfixed)
      X Q βhat denominator β)
    (hlinear : ∀ n ω, βhat n ω - β =
      totalScore Area X n ω / denominator n ω)
    (hQmeas : ∀ n b, AEMeasurable (Q n b) Pfixed)
    (hβmeas : ∀ n, AEMeasurable (βhat n) Pfixed)
    (hdenmeas : ∀ n, AEMeasurable (denominator n) Pfixed) :
    TendstoInDistribution
      (strongIVWaldStatistic Area X Q βhat denominator β)
      atTop Z (fun _ : ℕ => Pfixed) Plim := by
  let pluginScore : ℕ → Ω → ℝ := fun n ω =>
    totalScore Area X n ω /
      Real.sqrt (replacementVarianceHat Area X Q βhat β n ω)
  let seInv : ℕ → Ω → ℝ :=
    replacementInverseSERatio Area (fun _ : ℕ => Pfixed) X Q βhat β
  have hCLT := blockScore_tendstoInDistribution_gaussian
    Area (fun _ : ℕ => Pfixed) X Z hZ h
  have hSErow := replacementInverseSERatio_tendstoInMeasure_one
    Area (fun _ : ℕ => Pfixed) X Q βhat β h hstrong.residual_replacement_rate
  have hSE : TendstoInMeasure Pfixed seInv atTop (fun _ => (1 : ℝ)) :=
    tendstoInRowMeasure_const_iff.mp hSErow
  have hPluginMeas (n : ℕ) :
      AEMeasurable (fun ω => replacementVarianceHat Area X Q βhat β n ω) Pfixed := by
    exact Finset.aemeasurable_fun_sum Finset.univ fun b _ =>
      ((h.aemeasurable n b).sub
        ((hβmeas n).sub_const β |>.mul (hQmeas n b))).pow_const 2
  have hSEmeas (n : ℕ) : AEMeasurable (seInv n) Pfixed := by
    exact aemeasurable_const.div (hPluginMeas n).sqrt
  have hplugin : TendstoInDistribution pluginScore atTop Z
      (fun _ : ℕ => Pfixed) Plim := by
    apply Asymptotics.studentized_tendstoInDistribution_of_clt_and_se_inv_consistency
      (normalizedTotalScore Area X (fun _ : ℕ => Pfixed)) seInv pluginScore Z
      hCLT hSE hSEmeas
    intro n
    exact Filter.Eventually.of_forall fun ω => by
      have hsV : Real.sqrt (totalVariance Area X (fun _ : ℕ => Pfixed) n) ≠ 0 :=
        (Real.sqrt_pos.mpr (h.totalVariance_pos n)).ne'
      by_cases hsH : Real.sqrt (replacementVarianceHat Area X Q βhat β n ω) = 0
      · simp [pluginScore, seInv, normalizedTotalScore, replacementInverseSERatio, hsH]
      · dsimp [pluginScore, seInv, normalizedTotalScore, replacementInverseSERatio]
        field_simp [hsV, hsH]
  let remainder : ℕ → Ω → ℝ := fun n ω =>
    strongIVWaldStatistic Area X Q βhat denominator β n ω - pluginScore n ω
  have hrem : TendstoInMeasure Pfixed remainder atTop (fun _ => (0 : ℝ)) := by
    rw [tendstoInMeasure_iff_dist]
    intro ε hε
    have hbad := hstrong.denominator_positive
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      tendsto_const_nhds hbad
      (Filter.Eventually.of_forall fun _ => bot_le)
      (Filter.Eventually.of_forall fun n => measure_mono ?_)
    intro ω hω
    by_contra hnot
    have hpos : 0 < denominator n ω := lt_of_not_ge hnot
    have heq := strongIVWaldStatistic_eq_score_of_denominator_pos
      Area X Q βhat denominator β hlinear n ω hpos
    dsimp [remainder, pluginScore] at hω
    rw [heq] at hω
    simp at hω
    exact (not_le_of_gt hε) hω
  have hremmeas (n : ℕ) : AEMeasurable (remainder n) Pfixed := by
    have hwald : AEMeasurable
        (strongIVWaldStatistic Area X Q βhat denominator β n) Pfixed := by
      exact ((hβmeas n).sub_const β).div
        ((hPluginMeas n).sqrt.div (hdenmeas n).abs)
    have hp : AEMeasurable (pluginScore n) Pfixed := by
      exact (Finset.aemeasurable_fun_sum Finset.univ
        (fun b _ => h.aemeasurable n b)).div (hPluginMeas n).sqrt
    exact hwald.sub hp
  exact Asymptotics.tendstoInDistribution_of_clt_and_op_remainder
    pluginScore remainder
    (strongIVWaldStatistic Area X Q βhat denominator β) Z
    hplugin hrem hremmeas
    (fun n => Filter.Eventually.of_forall fun ω => by
      dsimp [remainder]
      ring)

/-- Strong-IV Wald interval coverage from the existing portmanteau theorem. -/
theorem strongIVWald_coverage_tendsto_to_nominal
    (X Q : (n : ℕ) → Area n → Ω → ℝ)
    (βhat denominator : ℕ → Ω → ℝ) (β : ℝ)
    (Z : Ωlim → ℝ) (z : ℝ) (target : NNReal)
    (hZ : HasLaw Z (gaussianReal 0 1) Plim)
    (h : BlockTriangularArrayAssumptions Area (fun _ : ℕ => Pfixed) X)
    (hstrong : StrongIVWaldAssumptions Area (fun _ : ℕ => Pfixed)
      X Q βhat denominator β)
    (hlinear : ∀ n ω, βhat n ω - β =
      totalScore Area X n ω / denominator n ω)
    (hQmeas : ∀ n b, AEMeasurable (Q n b) Pfixed)
    (hβmeas : ∀ n, AEMeasurable (βhat n) Pfixed)
    (hdenmeas : ∀ n, AEMeasurable (denominator n) Pfixed)
    (hfrontier : (Plim.map Z) (frontier (Set.Icc (-z) z)) = 0)
    (hlimit : ((Plim.map Z) (Set.Icc (-z) z)).toNNReal = target) :
    Tendsto
      (fun n => ((Pfixed.map
        (strongIVWaldStatistic Area X Q βhat denominator β n))
          (Set.Icc (-z) z)).toNNReal)
      atTop (nhds target) := by
  exact Asymptotics.interval_coverage_tendsto_to_nominal_of_tendstoInDistribution
    (strongIVWaldStatistic Area X Q βhat denominator β) Z z target
    (strongIVWald_tendstoInDistribution_gaussian Area X Q βhat denominator β
      Z hZ h hstrong hlinear hQmeas hβmeas hdenmeas)
    hfrontier hlimit

end FixedLawWald

end WaldAsymptotics

end ContinuousCCV.PanelIV
