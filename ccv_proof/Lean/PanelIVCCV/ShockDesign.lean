import PanelIVCCV.Algebra

/-!
# Exact shock-block identities for panel IV

An observation is indexed by `I`, an OEWS donor block by `Area`, and a
coordinate of its complete source-year path by `Time`. Missing area-years are
represented by setting the corresponding exposure to zero. All design arrays
in this file are finite and fixed.
-/

noncomputable section

open scoped BigOperators Matrix
open Finset

namespace ContinuousCCV.PanelIV

section Scores

variable {I Area Time : Type _} [Fintype I] [Fintype Area] [Fintype Time]

/-- Flattened index for one time coordinate of one area shock block. -/
abbrev ShockCoordinate (Area Time : Type _) := Area × Time

/-- Exposure array regarded as an observation-by-shock-coordinate matrix. -/
def exposureMatrix (L : I → Area → Time → ℝ) : Matrix I (ShockCoordinate Area Time) ℝ :=
  fun i q => L i q.1 q.2

/-- Area-time shocks regarded as a vector on the flattened shock coordinates. -/
def shockVector (ε : Area → Time → ℝ) : ShockCoordinate Area Time → ℝ :=
  fun q => ε q.1 q.2

/-- Constructed panel instrument `Zᵢ = ∑_b ∑_t Lᵢbt εbt`. -/
def instrument (L : I → Area → Time → ℝ) (ε : Area → Time → ℝ) (i : I) : ℝ :=
  ∑ b : Area, ∑ t : Time, L i b t * ε b t

/-- Exposure-weighted residual loading on coordinate `t` of area `b`. -/
def shockLoading (L : I → Area → Time → ℝ) (r : I → ℝ)
    (b : Area) (t : Time) : ℝ :=
  ∑ i : I, L i b t * r i

/-- Complete-path area score `X_b = ∑_t ε_bt (∑_i L_ibt r_i)`. -/
def blockScore (L : I → Area → Time → ℝ) (ε : Area → Time → ℝ)
    (r : I → ℝ) (b : Area) : ℝ :=
  ∑ t : Time, ε b t * shockLoading L r b t

/-- The nested-sum instrument is the exposure matrix applied to the shock vector. -/
theorem instrument_eq_mulVec
    (L : I → Area → Time → ℝ) (ε : Area → Time → ℝ) :
    instrument L ε = exposureMatrix L *ᵥ shockVector ε := by
  classical
  funext i
  simp [instrument, exposureMatrix, shockVector, Matrix.mulVec, dotProduct,
    Fintype.sum_prod_type]

/-- A shock loading is the corresponding coordinate of `L' r`. -/
theorem shockLoading_eq_transpose_mulVec
    (L : I → Area → Time → ℝ) (r : I → ℝ) :
    (fun q : ShockCoordinate Area Time => shockLoading L r q.1 q.2) =
      (exposureMatrix L).transpose *ᵥ r := by
  classical
  funext q
  simp [shockLoading, exposureMatrix, Matrix.mulVec, dotProduct]

/-- The observation-level IV score is exactly the sum of complete-path area scores. -/
theorem dot_instrument_eq_sum_blockScore
    (L : I → Area → Time → ℝ) (ε : Area → Time → ℝ) (r : I → ℝ) :
    dot (instrument L ε) r = ∑ b : Area, blockScore L ε r b := by
  classical
  unfold dot instrument blockScore shockLoading
  calc
    (∑ i : I, (∑ b : Area, ∑ t : Time, L i b t * ε b t) * r i) =
        ∑ i : I, ∑ b : Area, ∑ t : Time, L i b t * ε b t * r i := by
          apply Finset.sum_congr rfl
          intro i _hi
          rw [Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro b _hb
          rw [Finset.sum_mul]
    _ = ∑ b : Area, ∑ t : Time, ∑ i : I, L i b t * ε b t * r i := by
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro b _hb
          rw [Finset.sum_comm]
    _ = ∑ b : Area, ∑ t : Time, ε b t * ∑ i : I, L i b t * r i := by
          apply Finset.sum_congr rfl
          intro b _hb
          apply Finset.sum_congr rfl
          intro t _ht
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro i _hi
          ring

end Scores

section Covariance

variable {I Area Time Ω : Type _}
variable [Fintype I] [Fintype Area] [Fintype Time] [Fintype Ω]

/-- Finite-design covariance between two primitive area-time shocks. -/
def primitiveShockCovariance
    (p : Ω → ℝ) (ε : Ω → Area → Time → ℝ)
    (b : Area) (t : Time) (c : Area) (s : Time) : ℝ :=
  FiniteDesign.covKernel p (fun (ω : Ω) (q : ShockCoordinate Area Time) => ε ω q.1 q.2)
    (b, t) (c, s)

/-- Covariance kernel pushed from primitive shocks to constructed instruments: `L Γ L'`. -/
def pushforwardKernel
    (L : I → Area → Time → ℝ)
    (Γ : Area → Time → Area → Time → ℝ) (i j : I) : ℝ :=
  ∑ b : Area, ∑ t : Time, ∑ c : Area, ∑ s : Time,
    L i b t * Γ b t c s * L j c s

/-- Primitive shock covariance regarded as a matrix on flattened coordinates. -/
def shockCovarianceMatrix
    (Γ : Area → Time → Area → Time → ℝ) :
    Matrix (ShockCoordinate Area Time) (ShockCoordinate Area Time) ℝ :=
  fun q q' => Γ q.1 q.2 q'.1 q'.2

/-- The explicit covariance pushforward agrees with matrix multiplication `L Γ L'`. -/
theorem pushforwardKernel_eq_matrix
    (L : I → Area → Time → ℝ)
    (Γ : Area → Time → Area → Time → ℝ) :
    (fun i j => pushforwardKernel L Γ i j) =
      exposureMatrix L * (shockCovarianceMatrix Γ * (exposureMatrix L).transpose) := by
  classical
  ext i j
  simp [pushforwardKernel, exposureMatrix, shockCovarianceMatrix, Matrix.mul_apply,
    Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro b _hb
  apply Finset.sum_congr rfl
  intro t _ht
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro c _hc
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s _hs
  ring

private theorem expectation_instrument_coordinate
    (p : Ω → ℝ) (ε : Ω → Area → Time → ℝ)
    (L : I → Area → Time → ℝ) (i : I) :
    FiniteDesign.expectation p (fun ω => instrument L (ε ω) i) =
      ∑ b : Area, ∑ t : Time,
        L i b t * FiniteDesign.expectation p (fun ω => ε ω b t) := by
  classical
  unfold FiniteDesign.expectation instrument
  calc
    (∑ ω : Ω, p ω * ∑ b : Area, ∑ t : Time, L i b t * ε ω b t) =
        ∑ ω : Ω, ∑ b : Area, ∑ t : Time, p ω * (L i b t * ε ω b t) := by
          apply Finset.sum_congr rfl
          intro ω _hω
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro b _hb
          rw [Finset.mul_sum]
    _ = ∑ b : Area, ∑ t : Time, ∑ ω : Ω, p ω * (L i b t * ε ω b t) := by
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro b _hb
          rw [Finset.sum_comm]
    _ = ∑ b : Area, ∑ t : Time, L i b t * ∑ ω : Ω, p ω * ε ω b t := by
          apply Finset.sum_congr rfl
          intro b _hb
          apply Finset.sum_congr rfl
          intro t _ht
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro ω _hω
          ring

private theorem centeredD_instrument
    (p : Ω → ℝ) (ε : Ω → Area → Time → ℝ)
    (L : I → Area → Time → ℝ) (i : I) (ω : Ω) :
    FiniteDesign.centeredD p (fun ω' => instrument L (ε ω')) i ω =
      ∑ b : Area, ∑ t : Time, L i b t *
        FiniteDesign.centeredD p
          (fun (ω' : Ω) (q : ShockCoordinate Area Time) => ε ω' q.1 q.2) (b, t) ω := by
  classical
  unfold FiniteDesign.centeredD
  rw [expectation_instrument_coordinate]
  unfold instrument
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro b _hb
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro t _ht
  ring

private theorem weighted_sum_mul_sum_nested
    (a c : Area → Time → ℝ) (w : ℝ) :
    w * ((∑ b : Area, ∑ t : Time, a b t) *
      (∑ b : Area, ∑ t : Time, c b t)) =
      ∑ b : Area, ∑ t : Time, ∑ d : Area, ∑ s : Time,
        w * (a b t * c d s) := by
  classical
  calc
    w * ((∑ b : Area, ∑ t : Time, a b t) *
        (∑ b : Area, ∑ t : Time, c b t)) =
      w * ((∑ q : ShockCoordinate Area Time, a q.1 q.2) *
        (∑ q : ShockCoordinate Area Time, c q.1 q.2)) := by
          simp only [Fintype.sum_prod_type]
    _ = ∑ q : ShockCoordinate Area Time, ∑ q' : ShockCoordinate Area Time,
        w * (a q.1 q.2 * c q'.1 q'.2) := by
          rw [Fintype.sum_mul_sum, Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro q _hq
          rw [Finset.mul_sum]
    _ = ∑ b : Area, ∑ t : Time, ∑ d : Area, ∑ s : Time,
        w * (a b t * c d s) := by
          simp only [Fintype.sum_prod_type]

/-- Covariance commutes with the fixed linear exposure map: `Cov(Lε) = L Cov(ε) L'`. -/
theorem instrument_covKernel_eq_pushforwardKernel
    (p : Ω → ℝ) (ε : Ω → Area → Time → ℝ)
    (L : I → Area → Time → ℝ) :
    FiniteDesign.covKernel p (fun ω => instrument L (ε ω)) =
      pushforwardKernel L (primitiveShockCovariance p ε) := by
  classical
  funext i j
  unfold FiniteDesign.covKernel pushforwardKernel primitiveShockCovariance
  simp_rw [centeredD_instrument]
  unfold FiniteDesign.expectation
  calc
    _ =
      ∑ ω : Ω, ∑ b : Area, ∑ t : Time, ∑ c : Area, ∑ s : Time,
        p ω *
          ((L i b t * FiniteDesign.centeredD p
              (fun (ω' : Ω) (q : ShockCoordinate Area Time) => ε ω' q.1 q.2) (b, t) ω) *
           (L j c s * FiniteDesign.centeredD p
              (fun (ω' : Ω) (q : ShockCoordinate Area Time) => ε ω' q.1 q.2) (c, s) ω)) := by
        apply Finset.sum_congr rfl
        intro ω _hω
        exact weighted_sum_mul_sum_nested
          (fun b t => L i b t * FiniteDesign.centeredD p
            (fun (ω' : Ω) (q : ShockCoordinate Area Time) => ε ω' q.1 q.2) (b, t) ω)
          (fun c s => L j c s * FiniteDesign.centeredD p
            (fun (ω' : Ω) (q : ShockCoordinate Area Time) => ε ω' q.1 q.2) (c, s) ω)
          (p ω)
    _ = ∑ b : Area, ∑ t : Time, ∑ c : Area, ∑ s : Time, ∑ ω : Ω,
        p ω *
          ((L i b t * FiniteDesign.centeredD p
              (fun (ω' : Ω) (q : ShockCoordinate Area Time) => ε ω' q.1 q.2) (b, t) ω) *
           (L j c s * FiniteDesign.centeredD p
              (fun (ω' : Ω) (q : ShockCoordinate Area Time) => ε ω' q.1 q.2) (c, s) ω)) := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro b _hb
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro t _ht
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro c _hc
        rw [Finset.sum_comm]
    _ = ∑ b : Area, ∑ t : Time, ∑ c : Area, ∑ s : Time,
        L i b t *
          (∑ ω : Ω, p ω *
            (FiniteDesign.centeredD p
                (fun (ω' : Ω) (q : ShockCoordinate Area Time) => ε ω' q.1 q.2) (b, t) ω *
             FiniteDesign.centeredD p
                (fun (ω' : Ω) (q : ShockCoordinate Area Time) => ε ω' q.1 q.2) (c, s) ω)) *
          L j c s := by
        apply Finset.sum_congr rfl
        intro b _hb
        apply Finset.sum_congr rfl
        intro t _ht
        apply Finset.sum_congr rfl
        intro c _hc
        apply Finset.sum_congr rfl
        intro s _hs
        rw [Finset.mul_sum, Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro ω _hω
        ring

/-- Primitive covariance quadratic form evaluated at the exposure loadings. -/
def shockQuadratic
    (Γ : Area → Time → Area → Time → ℝ)
    (ell : Area → Time → ℝ) : ℝ :=
  ∑ b : Area, ∑ t : Time, ∑ c : Area, ∑ s : Time,
    ell b t * Γ b t c s * ell c s

/-- Observation-space and shock-space quadratic forms are exactly equal. -/
theorem quad_pushforwardKernel_eq_shockQuadratic
    (L : I → Area → Time → ℝ)
    (Γ : Area → Time → Area → Time → ℝ) (r : I → ℝ) :
    DesignCovariance.quad r (pushforwardKernel L Γ) =
      shockQuadratic Γ (shockLoading L r) := by
  classical
  let X : Matrix I (ShockCoordinate Area Time) ℝ := exposureMatrix L
  let G : Matrix (ShockCoordinate Area Time) (ShockCoordinate Area Time) ℝ :=
    shockCovarianceMatrix Γ
  let ell : ShockCoordinate Area Time → ℝ := X.transpose *ᵥ r
  let A : Matrix I I ℝ := X * (G * X.transpose)
  have hPush : (fun i j => pushforwardKernel L Γ i j) = A := by
    simpa [X, G] using pushforwardKernel_eq_matrix (L := L) (Γ := Γ)
  have hEll : ell = fun q => shockLoading L r q.1 q.2 := by
    simpa [ell, X] using (shockLoading_eq_transpose_mulVec (L := L) (r := r)).symm
  change DesignCovariance.quad r (fun i j => pushforwardKernel L Γ i j) = _
  rw [hPush]
  unfold DesignCovariance.quad
  have hleft : (∑ i : I, ∑ j : I, r i * A i j * r j) = r ⬝ᵥ (A *ᵥ r) := by
    change (∑ i : I, ∑ j : I, r i * A i j * r j) =
      ∑ i : I, r i * ∑ j : I, A i j * r j
    apply Finset.sum_congr rfl
    intro i _hi
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _hj
    ring
  rw [hleft]
  change r ⬝ᵥ ((X * (G * X.transpose)) *ᵥ r) = _
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
  change ell ⬝ᵥ (G *ᵥ ell) = shockQuadratic Γ (shockLoading L r)
  rw [hEll]
  simp [dotProduct, Matrix.mulVec, shockQuadratic, G, shockCovarianceMatrix,
    Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro b _hb
  apply Finset.sum_congr rfl
  intro t _ht
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro c _hc
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s _hs
  ring

/-- Positive semidefiniteness is preserved by the fixed exposure pushforward. -/
theorem pushforwardKernel_isPSD
    (L : I → Area → Time → ℝ)
    (Γ : Area → Time → Area → Time → ℝ)
    (hPSD : DesignCovariance.IsPSD (shockCovarianceMatrix Γ)) :
    DesignCovariance.IsPSD (pushforwardKernel L Γ) := by
  intro r
  rw [quad_pushforwardKernel_eq_shockQuadratic]
  have h := hPSD (fun q : ShockCoordinate Area Time => shockLoading L r q.1 q.2)
  simpa [DesignCovariance.quad, shockQuadratic, shockCovarianceMatrix,
    Fintype.sum_prod_type] using h

/-- Primitive covariance vanishes between distinct area blocks, with no within-area restriction. -/
def CrossAreaIndependent
    (Γ : Area → Time → Area → Time → ℝ) : Prop :=
  ∀ b c t s, b ≠ c → Γ b t c s = 0

/-- Exact variance contribution of one area, retaining every cross-time covariance term. -/
def areaBlockVariance
    (L : I → Area → Time → ℝ)
    (Γ : Area → Time → Area → Time → ℝ)
    (r : I → ℝ) (b : Area) : ℝ :=
  ∑ t : Time, ∑ s : Time,
    shockLoading L r b t * Γ b t b s * shockLoading L r b s

/-- Cross-area independence reduces the shock quadratic form to additive area-block variances. -/
theorem shockQuadratic_eq_sum_areaBlockVariance [DecidableEq Area]
    (L : I → Area → Time → ℝ)
    (Γ : Area → Time → Area → Time → ℝ) (r : I → ℝ)
    (hCross : CrossAreaIndependent Γ) :
    shockQuadratic Γ (shockLoading L r) =
      ∑ b : Area, areaBlockVariance L Γ r b := by
  classical
  unfold shockQuadratic areaBlockVariance
  apply Finset.sum_congr rfl
  intro b _hb
  apply Finset.sum_congr rfl
  intro t _ht
  rw [Finset.sum_eq_single b]
  · intro c _hc hcb
    apply Finset.sum_eq_zero
    intro s _hs
    rw [hCross b c t s (Ne.symm hcb)]
    ring
  · simp

/--
Exact finite-design score variance is the sum of area-block variances under
cross-area independence; serial covariance within each area remains present.
-/
theorem variance_dot_instrument_eq_sum_areaBlockVariance [DecidableEq Area]
    (p : Ω → ℝ) (ε : Ω → Area → Time → ℝ)
    (L : I → Area → Time → ℝ) (r : I → ℝ)
    (hCross : CrossAreaIndependent (primitiveShockCovariance p ε)) :
    FiniteDesign.variance p (fun ω => dot (instrument L (ε ω)) r) =
      ∑ b : Area, areaBlockVariance L (primitiveShockCovariance p ε) r b := by
  rw [show (fun ω => dot (instrument L (ε ω)) r) =
      FiniteDesign.linearScore (fun ω => instrument L (ε ω)) r by rfl]
  rw [FiniteDesign.variance_linearScore_eq_quad_covKernel,
    instrument_covKernel_eq_pushforwardKernel,
    quad_pushforwardKernel_eq_shockQuadratic,
    shockQuadratic_eq_sum_areaBlockVariance L _ r hCross]

end Covariance

section FeasibleScores

variable {I Area Time : Type _} [Fintype I] [Fintype Area] [Fintype Time]

/-- Structural residual evaluated at an Anderson–Rubin null value. -/
def arResidual (y d : I → ℝ) (β₀ : ℝ) (i : I) : ℝ :=
  y i - β₀ * d i

/-- Anderson–Rubin score `T(β₀) = Z' r(β₀)`. -/
def arScore
    (L : I → Area → Time → ℝ) (ε : Area → Time → ℝ)
    (y d : I → ℝ) (β₀ : ℝ) : ℝ :=
  dot (instrument L ε) (arResidual y d β₀)

/-- Feasible shock-block variance estimator `∑_b X_b(β₀)^2`. -/
def blockScoreVarianceHat
    (L : I → Area → Time → ℝ) (ε : Area → Time → ℝ)
    (y d : I → ℝ) (β₀ : ℝ) : ℝ :=
  ∑ b : Area, (blockScore L ε (arResidual y d β₀) b) ^ 2

/-- Feasible coefficient standard error `sqrt(∑_b X_b(β̂)^2) / |Z'D|`. -/
def coefficientSE
    (L : I → Area → Time → ℝ) (ε : Area → Time → ℝ)
    (y d : I → ℝ) (βhat : ℝ) : ℝ :=
  Real.sqrt (blockScoreVarianceHat L ε y d βhat) /
    |dot (instrument L ε) d|

/-- The AR score is the exact sum of its area-block scores. -/
theorem arScore_eq_sum_blockScore
    (L : I → Area → Time → ℝ) (ε : Area → Time → ℝ)
    (y d : I → ℝ) (β₀ : ℝ) :
    arScore L ε y d β₀ =
      ∑ b : Area, blockScore L ε (arResidual y d β₀) b := by
  exact dot_instrument_eq_sum_blockScore L ε (arResidual y d β₀)

end FeasibleScores

section ScalarMixtureRestriction

variable {α G : Type _} [Fintype α] [Fintype G]

/-- Kernel retaining only observation-level diagonal variances. -/
def diagonalKernel [DecidableEq α] (v : α → ℝ) : α → α → ℝ :=
  fun i j => if i = j then v i else 0

/-- Kernel retaining covariance only within a supplied observation cluster. -/
def observationClusterKernel [DecidableEq G]
    (cluster : α → G) (K : α → α → ℝ) : α → α → ℝ :=
  fun i j => if cluster i = cluster j then K i j else 0

/-- Scalar mixture required by the original AAIW weighting formula. -/
def scalarMixtureKernel
    (lam : ℝ) (diagonal cluster : α → α → ℝ) : α → α → ℝ :=
  fun i j => (1 - lam) * diagonal i j + lam * cluster i j

/-- Design variance is linear in its covariance kernel. -/
theorem designVariance_kernel_linear
    (S a b : ℝ) (u : α → ℝ) (K H : α → α → ℝ) :
    DesignCovariance.designVariance S u
        (fun i j => a * K i j + b * H i j) =
      a * DesignCovariance.designVariance S u K +
        b * DesignCovariance.designVariance S u H := by
  classical
  unfold DesignCovariance.designVariance DesignCovariance.quad
  simp only [mul_add, add_mul, Finset.sum_add_distrib]
  have hK : (∑ i : α, ∑ j : α, u i * (a * K i j) * u j) =
      a * ∑ i : α, ∑ j : α, u i * K i j * u j := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  have hH : (∑ i : α, ∑ j : α, u i * (b * H i j) * u j) =
      b * ∑ i : α, ∑ j : α, u i * H i j * u j := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [hK, hH]
  ring

/-- Variance of a scalar-mixture kernel is the same scalar mixture of variances. -/
theorem designVariance_scalarMixtureKernel
    (S lam : ℝ) (u : α → ℝ) (D C : α → α → ℝ) :
    DesignCovariance.designVariance S u (scalarMixtureKernel lam D C) =
      (1 - lam) * DesignCovariance.designVariance S u D +
        lam * DesignCovariance.designVariance S u C := by
  exact designVariance_kernel_linear S (1 - lam) lam u D C

/--
The scalar AAIW variance is correct when, and here only because, the true
kernel is exactly the specified diagonal/cluster scalar mixture.
-/
theorem aaiwCombinedVariance_eq_designVariance_of_kernel_eq_scalarMixture
    (Omega : G → ℝ) (q S : ℝ) (u : α → ℝ)
    (D C trueKernel : α → α → ℝ)
    (htrue : trueKernel = scalarMixtureKernel (AAIWWeight.lambdaAAIW Omega q) D C) :
    AAIWWeight.combinedVariance Omega q
        (DesignCovariance.designVariance S u D)
        (DesignCovariance.designVariance S u C) =
      DesignCovariance.designVariance S u trueKernel := by
  rw [htrue, designVariance_scalarMixtureKernel]
  unfold AAIWWeight.combinedVariance
  ring

/-- Symmetric kernels agreeing on every quadratic form are identical. -/
theorem symmetricKernel_eq_of_quad_eq
    [DecidableEq α]
    (K H : α → α → ℝ)
    (hK : ∀ i j, K i j = K j i)
    (hH : ∀ i j, H i j = H j i)
    (hquad : ∀ r : α → ℝ,
      DesignCovariance.quad r K = DesignCovariance.quad r H) :
    K = H := by
  classical
  ext i j
  -- basis vector: 1 at index k, 0 elsewhere
  let e : α → α → ℝ := fun a k => if a = k then 1 else 0
  have he_diag : ∀ (k : α) (M : α → α → ℝ), DesignCovariance.quad (e · k) M = M k k := by
    intro k M
    unfold DesignCovariance.quad e
    simp
  have he_cross : ∀ (p q : α) (M : α → α → ℝ),
      (∑ a : α, ∑ b : α, e a p * M a b * e b q) = M p q := by
    intro p q M
    unfold e
    simp
  have hdiag_eq : ∀ k, K k k = H k k := by
    intro k
    have hqK := hquad (e · k)
    simpa [he_diag] using hqK
  by_cases hij : i = j
  · subst hij
    exact hdiag_eq i
  · -- polarization: use e_i + e_j
    let r : α → ℝ := fun a => e a i + e a j
    have hq_eq := hquad r
    unfold DesignCovariance.quad at hq_eq
    have hsum_K : (∑ a : α, ∑ b : α, r a * K a b * r b) = K i i + K j j + 2 * K i j := by
      unfold r
      simp only [mul_add, add_mul, Finset.sum_add_distrib]
      rw [he_cross i i K, he_cross i j K, he_cross j i K, he_cross j j K,
        hK j i]
      ring
    have hsum_H : (∑ a : α, ∑ b : α, r a * H a b * r b) = H i i + H j j + 2 * H i j := by
      unfold r
      simp only [mul_add, add_mul, Finset.sum_add_distrib]
      rw [he_cross i i H, he_cross i j H, he_cross j i H, he_cross j j H,
        hH j i]
      ring
    rw [hsum_K, hsum_H] at hq_eq
    rw [hdiag_eq i, hdiag_eq j] at hq_eq
    linarith

/-- Two `Fin 2` kernels with the same diagonal but different off-diagonal covariance. -/
def fin2DiagonalCovariance : Fin 2 → Fin 2 → ℝ :=
  fun i j => if i = j then 1 else 0

/-- Perfectly correlated `Fin 2` covariance kernel. -/
def fin2CorrelatedCovariance : Fin 2 → Fin 2 → ℝ := fun _ _ => 1

/-- Residual/loading vector exposing the off-diagonal variance difference. -/
def fin2UnitResidual : Fin 2 → ℝ := fun _ => 1

/-- Both counterexample kernels are positive semidefinite. -/
theorem fin2_counterexample_psd :
    DesignCovariance.IsPSD fin2DiagonalCovariance ∧
      DesignCovariance.IsPSD fin2CorrelatedCovariance := by
  constructor
  · intro u
    simp [DesignCovariance.quad, fin2DiagonalCovariance, Fin.sum_univ_two]
    nlinarith [sq_nonneg (u 0), sq_nonneg (u 1)]
  · intro u
    simp [DesignCovariance.quad, fin2CorrelatedCovariance, Fin.sum_univ_two]
    nlinarith [sq_nonneg (u 0 + u 1)]

/-- The counterexample kernels have identical marginal variances. -/
theorem fin2_counterexample_same_diagonal (i : Fin 2) :
    fin2DiagonalCovariance i i = fin2CorrelatedCovariance i i := by
  simp [fin2DiagonalCovariance, fin2CorrelatedCovariance]

/-- Their IV/AR score variances differ because one has off-diagonal covariance. -/
theorem fin2_counterexample_different_score_variance :
    DesignCovariance.quad fin2UnitResidual fin2DiagonalCovariance = 2 ∧
      DesignCovariance.quad fin2UnitResidual fin2CorrelatedCovariance = 4 := by
  norm_num [DesignCovariance.quad, fin2UnitResidual, fin2DiagonalCovariance,
    fin2CorrelatedCovariance, Fin.sum_univ_two]

/-- The same counterexample yields different scaled IV/AR design variances. -/
theorem fin2_counterexample_different_designVariance :
    DesignCovariance.designVariance 1 fin2UnitResidual fin2DiagonalCovariance = 2 ∧
      DesignCovariance.designVariance 1 fin2UnitResidual fin2CorrelatedCovariance = 4 := by
  simpa [DesignCovariance.designVariance, ClusterLevel.scale] using
    fin2_counterexample_different_score_variance

section ConditionalBinaryRecovery

variable {Cluster : Type _} [Fintype Cluster] [DecidableEq Cluster]
variable {n : Cluster → ℕ} [∀ g, NeZero (n g)]
variable (W : ∀ g, Fin (n g) → Bool)

/--
The existing binary bridge recovers the AAIW formula only conditional on the
same scalar-kernel restriction; binarity alone does not establish that
restriction.
-/
theorem binaryAAIW_bridge_of_kernel_eq_scalarMixture
    (q S : ℝ) (u : α → ℝ) (D C trueKernel : α → α → ℝ)
    (htrue : trueKernel = scalarMixtureKernel
      (AAIWWeight.lambdaAAIW (AAIWWeight.binaryClusterVariation W) q) D C) :
    AAIWWeight.combinedVariance (AAIWWeight.continuousClusterVariation W) q
        (DesignCovariance.designVariance S u D)
        (DesignCovariance.designVariance S u C) =
      DesignCovariance.designVariance S u trueKernel := by
  calc
    AAIWWeight.combinedVariance (AAIWWeight.continuousClusterVariation W) q
        (DesignCovariance.designVariance S u D)
        (DesignCovariance.designVariance S u C) =
      AAIWWeight.combinedVariance (AAIWWeight.binaryClusterVariation W) q
        (DesignCovariance.designVariance S u D)
        (DesignCovariance.designVariance S u C) :=
      AAIWWeight.binary_bridge_combinedVariance W q _ _
    _ = DesignCovariance.designVariance S u trueKernel :=
      aaiwCombinedVariance_eq_designVariance_of_kernel_eq_scalarMixture
        (AAIWWeight.binaryClusterVariation W) q S u D C trueKernel htrue

end ConditionalBinaryRecovery

end ScalarMixtureRestriction

section CompileTimeExamples

/-! Small executable-by-elaboration designs guarding the intended indexing semantics. -/

/-- Hand-calculated two-observation, one-area, two-time exposure array. -/
def handExposure : Fin 2 → Fin 1 → Fin 2 → ℝ
  | i, _, t => if i = 0 then (if t = 0 then 1 else 2)
    else (if t = 0 then 3 else 4)

/-- Hand-calculated two-coordinate shock path. -/
def handShock : Fin 1 → Fin 2 → ℝ
  | _, t => if t = 0 then 5 else 6

/-- The hand exposure matrix produces instruments 17 and 39. -/
example : instrument handExposure handShock 0 = 17 ∧
    instrument handExposure handShock 1 = 39 := by
  norm_num [instrument, handExposure, handShock, Fin.sum_univ_two]

/-- One donor area's same shock is reused by both target observations. -/
def reusedDonorExposure : Fin 2 → Fin 1 → Fin 1 → ℝ := fun _ _ _ => 1

/-- Donor reuse affects both observations and is not split into independent target clusters. -/
example : instrument reusedDonorExposure (fun _ _ => (2 : ℝ)) 0 = 2 ∧
    instrument reusedDonorExposure (fun _ _ => (2 : ℝ)) 1 = 2 := by
  norm_num [instrument, reusedDonorExposure, Fin.sum_univ_one]

/-- A missing area-year is represented by exactly zero exposure. -/
def missingYearExposure : Fin 1 → Fin 1 → Fin 2 → ℝ :=
  fun _ _ t => if t = 0 then 3 else 0

/-- The missing time coordinate contributes zero regardless of its shock value. -/
example : instrument missingYearExposure
    (fun _ t => if t = 0 then (2 : ℝ) else 1000) 0 = 6 := by
  norm_num [instrument, missingYearExposure, Fin.sum_univ_two]

/-- With two perfectly correlated times in one area, both cross-time terms remain. -/
example : areaBlockVariance
    (fun _ : Fin 1 => fun _ : Fin 1 => fun _ : Fin 2 => (1 : ℝ))
    (fun _ : Fin 1 => fun _ : Fin 2 => fun _ : Fin 1 => fun _ : Fin 2 => (1 : ℝ))
    (fun _ : Fin 1 => (1 : ℝ)) 0 = 4 := by
  norm_num [areaBlockVariance, shockLoading, Fin.sum_univ_one, Fin.sum_univ_two]

/-- Two cross-area-independent blocks contribute additively. -/
example : shockQuadratic
    (fun b : Fin 2 => fun _ : Fin 1 => fun c : Fin 2 => fun _ : Fin 1 =>
      if b = c then (1 : ℝ) else 0)
    (fun _ : Fin 2 => fun _ : Fin 1 => (1 : ℝ)) = 2 := by
  norm_num [shockQuadratic, Fin.sum_univ_one, Fin.sum_univ_two]

/-- The `Fin 2` counterexample is checked at elaboration time. -/
example : DesignCovariance.quad fin2UnitResidual fin2DiagonalCovariance ≠
    DesignCovariance.quad fin2UnitResidual fin2CorrelatedCovariance := by
  rw [fin2_counterexample_different_score_variance.1,
    fin2_counterexample_different_score_variance.2]
  norm_num

/-- Conditional binary recovery compiles when the true scalar-mixture identity is supplied. -/
example (q S : ℝ) (u : Fin 1 → ℝ) (D C : Fin 1 → Fin 1 → ℝ) :
    AAIWWeight.combinedVariance
        (AAIWWeight.continuousClusterVariation
          (fun _ : Fin 1 => fun _ : Fin 1 => false)) q
        (DesignCovariance.designVariance S u D)
        (DesignCovariance.designVariance S u C) =
      DesignCovariance.designVariance S u
        (scalarMixtureKernel
          (AAIWWeight.lambdaAAIW
            (AAIWWeight.binaryClusterVariation
              (fun _ : Fin 1 => fun _ : Fin 1 => false)) q) D C) := by
  exact binaryAAIW_bridge_of_kernel_eq_scalarMixture
    (fun _ : Fin 1 => fun _ : Fin 1 => false) q S u D C _ rfl

end CompileTimeExamples

end ContinuousCCV.PanelIV
