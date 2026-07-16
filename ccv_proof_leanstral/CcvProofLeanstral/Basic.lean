import Mathlib

open Filter
open scoped Topology

namespace CcvProof

/-!
# Binary Causal Cluster Variance Estimator

This file proves core properties of the binary Causal Cluster Variance (CCV) estimator
for the Abadie-Athey-Imbens-Wooldridge estimator.
-/

/-- The target variance as a function of weight `q` and unit/cluster variances `v1`, `vCluster`.
    `targetVariance(q, v1, vCluster) = q * v1 + (1 - q) * vCluster`. -/
def targetVariance (q v1 vCluster : ℝ) : ℝ :=
  q * v1 + (1 - q) * vCluster

/-- The CCV estimator: plug-in estimate of `targetVariance` using estimates `qHat`, `V1Hat`, `VClusterHat`. -/
def estimator (qHat V1Hat VClusterHat : ℝ) : ℝ :=
  targetVariance qHat V1Hat VClusterHat

/-! ### q = 0 and q = 1 simplifications -/

/-- When `q = 0`, the target variance reduces to the cluster variance. -/
theorem targetVariance_zero (v1 vCluster : ℝ) : targetVariance 0 v1 vCluster = vCluster := by
  unfold targetVariance
  ring

/-- When `q = 1`, the target variance reduces to the unit-level variance. -/
theorem targetVariance_one (v1 vCluster : ℝ) : targetVariance 1 v1 vCluster = v1 := by
  unfold targetVariance
  ring

/-! ### Cluster-correction identity -/

/-- Cluster-correction identity: `targetVariance(q, v1, vCluster) - vCluster = q * (v1 - vCluster)`. -/
theorem cluster_correction_identity (q v1 vCluster : ℝ) :
    targetVariance q v1 vCluster - vCluster = q * (v1 - vCluster) := by
  unfold targetVariance
  ring

/-! ### Convex-combination form -/

/-- `targetVariance` expressed as a convex combination of `v1` and `vCluster` with weights `q` and `1-q`.
    The weights are nonnegative and sum to `1` when `0 ≤ q ≤ 1`. -/
theorem convex_combination_form (q v1 vCluster : ℝ) :
    targetVariance q v1 vCluster = q * v1 + (1 - q) * vCluster :=
  rfl

/-! ### Nonnegativity -/

/-- Under `0 ≤ q ≤ 1` and nonnegative component variances, the target variance is nonnegative. -/
theorem targetVariance_nonneg (q v1 vCluster : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hv1 : 0 ≤ v1) (hvCluster : 0 ≤ vCluster) : 0 ≤ targetVariance q v1 vCluster := by
  unfold targetVariance
  have h1q : 0 ≤ 1 - q := by linarith
  have hqv1 : 0 ≤ q * v1 := mul_nonneg hq0 hv1
  have hqvCluster : 0 ≤ (1 - q) * vCluster := mul_nonneg h1q hvCluster
  nlinarith

/-! ### Consistency -/

/-- Consistency of the CCV estimator: if `qHat n → q`, `V1Hat n → v1`, and `VClusterHat n → vCluster`
    as `n → ∞` (i.e. along `Filter.atTop`), then `estimator(qHat n, V1Hat n, VClusterHat n) → targetVariance(q, v1, vCluster)`. -/
theorem consistency (q v1 vCluster : ℝ)
    (qHat V1Hat VClusterHat : ℕ → ℝ)
    (hq : Tendsto qHat atTop (𝓝 q))
    (hV1 : Tendsto V1Hat atTop (𝓝 v1))
    (hVCluster : Tendsto VClusterHat atTop (𝓝 vCluster)) :
    Tendsto (λ n => estimator (qHat n) (V1Hat n) (VClusterHat n)) atTop (𝓝 (targetVariance q v1 vCluster)) := by
  have h_cont : Continuous (λ (x : ℝ × ℝ × ℝ) => targetVariance x.1 x.2.1 x.2.2) := by
    unfold targetVariance
    -- targetVariance(x,y,z) = x*y + (1-x)*z, a polynomial, hence continuous
    refine Continuous.add ?_ ?_
    · -- x*y is continuous: fst * (fst ∘ snd)
      refine Continuous.mul continuous_fst ?_
      exact continuous_fst.comp continuous_snd
    · -- (1-x)*z is continuous: (1 - fst) * (snd ∘ snd)
      refine Continuous.mul (Continuous.sub continuous_const continuous_fst) ?_
      exact continuous_snd.comp continuous_snd
  have h_triple : Tendsto (λ n => (qHat n, V1Hat n, VClusterHat n)) atTop (𝓝 (q, v1, vCluster)) :=
    hq.prodMk_nhds (hV1.prodMk_nhds hVCluster)
  have h_target : Tendsto (λ n => targetVariance (qHat n) (V1Hat n) (VClusterHat n)) atTop (𝓝 (targetVariance q v1 vCluster)) :=
    h_cont.tendsto (q, v1, vCluster) |>.comp h_triple
  simpa [estimator] using h_target

end CcvProof
