# Panel-IV CCV extension: proof status and empirical interpretation

The `PanelIVCCV` library formalizes a shock-block variance design for a
residualized, just-identified panel IV. Observation `i` is a county-year, area
`b` is an OEWS area code, and `t` is a coordinate of that area's complete
source-year wage path. A missing area-year is encoded by zero exposure.

The fixed-design score is

\[
X_b(\beta_0)=\sum_t\varepsilon_{bt}
  \sum_i \widetilde L_{ibt}(\widetilde Y_i-\beta_0\widetilde D_i),
\qquad T(\beta_0)=\sum_bX_b(\beta_0),
\]

and the feasible variance is `Σ_b X_b(β₀)^2`. Complete paths are kept in one
area block, so arbitrary serial covariance within an area and reuse of one
donor area by several target observations are both retained automatically.

## Proof-status table

| Result | Main public declarations | Status and empirical meaning |
|---|---|---|
| Concrete FWL residual maker | `residualKernel_isResidualMaker` | Proved from a full-column-rank nuisance basis and a supplied two-sided inverse of `X'X`. Nuisance columns represent county FE, year FE, and non-collinear included controls. |
| Exact just-ID algebra | `justIDBetaHat_sub`, `score_eq_zero_iff_eq_justIDBetaHat`, `fullIVMomentSystem_iff_justIDBetaHat`, `twoSLS_unit_eq_justIDBetaHat` | Proved with every nonzero denominator stated explicitly. Lean's total division is never used to hide a relevance condition. |
| Exposure/FWL commutation | `residualize_exposureInstrument` | Proved: applying the same residual maker to the constructed instrument equals constructing it from residualized exposures. Exposures and the residual maker are fixed conditional-design objects. |
| Score decomposition | `dot_instrument_eq_sum_blockScore`, `arScore_eq_sum_blockScore` | Proved exactly in finite samples. The target-observation score is the sum of complete-path OEWS-area scores. |
| Covariance pushforward | `instrument_covKernel_eq_pushforwardKernel`, `quad_pushforwardKernel_eq_shockQuadratic`, `pushforwardKernel_isPSD` | Proved: `Cov(Lε)=LΓL'`, the observation- and shock-space quadratic forms agree, and PSD is preserved. |
| Area-block exact variance | `shockQuadratic_eq_sum_areaBlockVariance`, `variance_dot_instrument_eq_sum_areaBlockVariance` | Proved under `CrossAreaIndependent`. Every within-area `t,s` covariance remains; only different-area covariance is set to zero. |
| Primitive non-iid block CLT | `normalizedTotalScore_charFun_tendsto`, `blockScore_tendstoInDistribution_gaussian` | Proved from `BlockTriangularArrayAssumptions`, not assumed. Rows may have different finite area types and different probability measures. |
| Analytic CLT ingredients | `norm_exp_I_mul_sub_quadratic_le`, `charFun_independent_finite_sum_eq_product`, `finiteProduct_telescope_norm_le` | Global cubic Taylor remainder, independent-sum characteristic-function product, and finite-product telescoping bound are all proved. |
| No-dominant-area consequences | `thirdMomentRatio_tendsto_zero`, `lindebergRatio_tendsto_zero` | Proved from `fourthMomentRatio → 0`. This is the formal Lyapunov/no-dominant-OEWS-area condition. |
| Feasible variance consistency | `varianceHat_div_totalVariance_tendstoInMeasure_one`, `sqrt_varianceHat_div_totalVariance_tendstoInMeasure_one`, `inverseSERatio_tendstoInMeasure_one` | Proved using independence of squared blocks, `IndepFun.variance_sum`, fourth moments, and Chebyshev. `TendstoInRowMeasure` handles row-varying laws. |
| Feasible AR inference | `residualizedAR_tendstoInDistribution_gaussian`, `arConfidenceSet_coverage_tendsto_to_nominal` | Proved for a common row law by specializing the primitive CLT and reusing the existing Slutsky and portmanteau theorems. No first-stage assumption is present. |
| Exact Wald linearization | `justIDBetaHat_sub_eq_arScore_div`, `blockScore_residual_replacement`, `blockScoreVarianceHat_replacement_expansion` | Proved exactly. The block identity is `X_b(βhat)=X_b(β)-(βhat-β)Q_b`. |
| Plug-in Wald variance | `replacementVarianceHat_div_totalVariance_tendstoInMeasure_one`, `replacementInverseSERatio_tendstoInMeasure_one` | Proved from the explicit rate `(βhat-β)^2 Σ_b Q_b^2/V_n →p 0`, using finite Cauchy–Schwarz and primitive feasible-variance consistency. |
| Strong-IV Wald inference | `StrongIVWaldAssumptions`, `strongIVWald_tendstoInDistribution_gaussian`, `strongIVWald_coverage_tendsto_to_nominal` | Proved with three additional requirements: the nonpositive denominator event vanishes, the coefficient is consistent, and residual replacement satisfies the explicit rate. Existing Slutsky and coverage results are reused. |
| Conditional scalar AAIW recovery | `designVariance_kernel_linear`, `aaiwCombinedVariance_eq_designVariance_of_kernel_eq_scalarMixture`, `binaryAAIW_bridge_of_kernel_eq_scalarMixture` | Proved only when the true covariance kernel literally equals the stated scalar mixture. Binary reduction alone does not imply this kernel restriction. |
| Scalar-mixture impossibility | `symmetricKernel_eq_of_quad_eq`, `fin2_counterexample_same_diagonal`, `fin2_counterexample_different_score_variance` | Proved: symmetric kernels agreeing for every residual vector are equal. The PSD `Fin 2` example has identical diagonals but different off-diagonal covariance and score/design variance. |

## Primitive asymptotic assumptions

`BlockTriangularArrayAssumptions` requires, row by row:

- measurable complete-path area scores;
- independence across OEWS areas;
- zero mean for every area score;
- finite fourth moments;
- strictly positive total variance; and
- `Σ_b E[X_nb^4] / V_n^2 → 0`.

The zero-mean requirement must come from pre-specified mean-zero OEWS wage
innovations or from a justified conditional mean-zero score restriction. Raw
wage levels are not made mean zero by the proof.

## Scope and limitations

- Serial dependence is unrestricted within an OEWS area because all source
  years for that area remain in one block.
- Cross-area dependence is outside the theorem. If it is empirically relevant,
  the block independence and exact additive-variance results do not apply.
- The main weak-IV-robust recommendation is AR inversion. Wald inference is a
  separate strong-first-stage result with coefficient-consistency and
  residual-replacement-rate assumptions.
- The original scalar AAIW lambda formula is not generally valid for this
  continuous panel IV. It is recovered only under the separately stated
  scalar-kernel equality. Equal marginal variances are insufficient.
- Numerical R implementation, shock construction, and empirical validation of
  the shock assumptions are downstream tasks and are not asserted here.

## Compile-time finite designs

`ShockDesign.lean` contains elaborated finite examples for a hand-calculated
exposure matrix, donor reuse by two target observations, a zero-exposure missing
area-year, two within-area time coordinates with cross-time covariance, two
additive independent areas, the `Fin 2` covariance counterexample, and
conditional binary scalar-mixture recovery.
