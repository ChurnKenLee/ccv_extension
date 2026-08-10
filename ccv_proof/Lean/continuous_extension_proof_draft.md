# Draft: A Covariance-Kernel Extension of AAIW (2023) to Continuous Treatment

## 1. Scope of the result

Abadie, Athey, Imbens, and Wooldridge (2023, henceforth AAIW) study when
clustered standard errors are justified by the sampling and treatment-assignment
design. Their fixed-effects analysis is written for a binary treatment. In that
case, demeaning treatment within a cluster produces the identity

\[
\frac{1}{n_g}\sum_{i=1}^{n_g}(W_{gi}-\bar W_g)^2
=\bar W_g(1-\bar W_g).
\]

AAIW use this binary identity in the weight of a causal cluster variance (CCV)
estimator that combines conventional robust and cluster-robust variance
estimators. The continuous-treatment argument formalized in
[`ContinuousCCV.lean`](./ContinuousCCV.lean) takes a different, more primitive
route. It does not try to reduce treatment variation to a scalar treatment
share. Instead, it retains the full design covariance of the residualized
treatment vector.

The word *extension* is used in this precise sense: the binary moment reduction
is replaced by a covariance-kernel calculation that is valid for any
real-valued treatment. The current proof is not a derivation of a
continuous-treatment version of AAIW's particular equation (20).

The central result is the following:

> **Continuous design-covariance result.** After residualizing the outcome and
> treatment with respect to the controls, suppose the coefficient estimator has
> the linear score representation
> \[
> \hat\beta-\beta=S^{-1}\widetilde D'u,
> \qquad S=\widetilde D'\widetilde D.
> \]
> If \(S\) is fixed across assignment states and
> \(\Sigma_D=\operatorname{Cov}_{p}(\widetilde D)\), then
> \[
> \operatorname{Var}_{p}(\hat\beta-\beta)
> =S^{-2}u'\Sigma_Du.
> \]
> If \(S\) is random, the exact formula instead uses
> \(X=\widetilde D/(\widetilde D'\widetilde D)\):
> \[
> \operatorname{Var}_{p}(\hat\beta-\beta)
> =u'\operatorname{Cov}_{p}(X)u.
> \]

This result is valid for arbitrary real-valued treatment under the stated
linear finite-design assumptions. It includes binary treatment as a special
case, but it should not be described as a proof that a particular scalar
continuous-treatment analogue of AAIW's equation (20) is valid. The compiled
Lean development proves the covariance-kernel result; it does not prove that
replacing \(\bar W_g(1-\bar W_g)\) by a continuous within-cluster second moment
in AAIW's CCV weight reproduces the correct design variance.

## 2. Starting point: the binary fixed-effects argument

Let \(g\) index clusters and \(i\) units within clusters. AAIW's fixed-effects
estimator can be written using treatment demeaned within cluster:

\[
\widetilde W_{gi}=W_{gi}-\bar W_g.
\]

Because \(W_{gi}\in\{0,1\}\), \(W_{gi}^2=W_{gi}\). Therefore,

\[
\begin{aligned}
\frac{1}{n_g}\sum_i \widetilde W_{gi}^2
&=\frac{1}{n_g}\sum_i
  \left(W_{gi}^2-2W_{gi}\bar W_g+\bar W_g^2\right)\\
&=\bar W_g-2\bar W_g^2+\bar W_g^2\\
&=\bar W_g(1-\bar W_g).
\end{aligned}
\]

AAIW's fixed-effects CCV estimator is a convex combination of the conventional
cluster and robust variance estimators,

\[
\widehat V_{\mathrm{CCV}}
=\widehat\lambda\,\widehat V_{\mathrm{cluster}}
+(1-\widehat\lambda)\widehat V_{\mathrm{robust}},
\]

where the weight is constructed from first and second moments across clusters
of \(\bar W_g(1-\bar W_g)\), together with the cluster sampling fraction.
Suppressing AAIW's sample-indicator notation, its structure is

\[
\widehat\lambda
=1-\widehat q_c
  \frac{\overline{\Omega}^{\,2}}{\overline{\Omega^2}},
\qquad
\Omega_g=\bar W_g(1-\bar W_g).
\]

AAIW derive this correction under their binary clustered sampling and
assignment model. Its purpose is to reduce the upward bias of the conventional
cluster estimator while retaining the design component that the robust
estimator can miss. The validity of that weight depends on AAIW's full design
argument, not merely on the fact that it lies between zero and one.

Two pieces of this binary argument survive without change:

1. the Frisch-Waugh-Lovell score representation of the coefficient; and
2. the expansion of squared cluster scores into diagonal and within-cluster
   cross-products.

The scalar reduction to \(\bar W_g(1-\bar W_g)\) does not survive. That is the
point at which the continuous proof changes.

## 3. Setup for continuous treatment

Let \(\alpha\) be a finite observation index and let \(\omega\in\Omega\) index a
state of the treatment-assignment design. Let \(p(\omega)\) be the design
probability. All variables below are understood after residualization with
respect to the fixed effects and other controls:

\[
\widetilde Y_i(\omega)
=\beta\,\widetilde D_i(\omega)+u_i.
\]

The proof in the current formalization treats \(u=(u_i)_{i\in\alpha}\) as fixed
across assignment states. Thus the exact finite-design theorem is a
constant-slope linear result. A causal interpretation requires a corresponding
condition on potential outcomes—for example, that after residualization the
potential outcome is affine in dose with common slope \(\beta\), and that the
remaining \(u_i\) is not changed by the assignment state.

The Lean file starts with the residualized arrays. It does not construct the
projection or annihilator matrix from an unresidualized regression. Thus “FWL”
below denotes the scalar regression identity after residualization; equivalence
to the original regression with controls is an external premise.

Define

\[
S(\omega)=\sum_i \widetilde D_i(\omega)^2,
\qquad
\hat\beta(\omega)
=\frac{\sum_i\widetilde D_i(\omega)\widetilde Y_i(\omega)}
       {S(\omega)}.
\]

We assume \(S(\omega)\ne0\) on every assignment state under consideration.

## 4. Step 1: the FWL score identity

Substituting the residualized outcome equation into the numerator gives

\[
\begin{aligned}
\sum_i \widetilde D_i\widetilde Y_i
&=\sum_i\widetilde D_i(\beta\widetilde D_i+u_i)\\
&=\beta\sum_i\widetilde D_i^2+\sum_i\widetilde D_i u_i\\
&=\beta S+\widetilde D'u.
\end{aligned}
\]

Hence

\[
\boxed{
\hat\beta-\beta=\frac{\widetilde D'u}{S}.
}
\]

This is an exact finite-sample identity and uses no binary-treatment
restriction. In the Lean development it is
`ObservationLevel.betaHat_error`.

## 5. Step 2: what conventional clustering adds

For score contribution

\[
\psi_{gi}=\widetilde D_{gi}u_{gi},
\]

the scalar robust and cluster-robust variance formulas, apart from any
finite-sample corrections, are

\[
\widehat V_{\mathrm{robust}}
=S^{-2}\sum_g\sum_i\psi_{gi}^2
\]

and

\[
\widehat V_{\mathrm{cluster}}
=S^{-2}\sum_g\left(\sum_i\psi_{gi}\right)^2.
\]

For each cluster,

\[
\left(\sum_i\psi_{gi}\right)^2
=\sum_i\psi_{gi}^2+\sum_{i\ne j}\psi_{gi}\psi_{gj}.
\]

Therefore,

\[
\boxed{
\widehat V_{\mathrm{cluster}}
=\widehat V_{\mathrm{robust}}
+S^{-2}\sum_g\sum_{i\ne j}\psi_{gi}\psi_{gj}.
}
\]

This identity, formalized as
`ClusterLevel.clusterVar_eq_robustVar_add_crossProductVar`, explains the
algebraic difference between conventional robust and clustered formulas. By
itself it does not show that either formula estimates the correct design
variance. Correctness depends on the assignment and sampling covariance
structure. This identity connects the new argument to the conventional
estimators studied by AAIW; it is not needed to prove the covariance-kernel
identity in the next section.

## 6. Step 3: retain the continuous assignment covariance

For any random treatment coordinate, define its design mean and centered value:

\[
\mu_i=E_p[\widetilde D_i],
\qquad
\widetilde D_i^c(\omega)=\widetilde D_i(\omega)-\mu_i.
\]

The assignment covariance kernel is

\[
\Sigma_{D,ij}
=E_p[\widetilde D_i^c\widetilde D_j^c]
=\operatorname{Cov}_p(\widetilde D_i,\widetilde D_j).
\]

Let the unscaled score be

\[
L(\omega)=\sum_i\widetilde D_i(\omega)u_i.
\]

Linearity of finite sums gives

\[
E_p[L]=\sum_i E_p[\widetilde D_i]u_i
\]

and therefore

\[
L-E_p[L]
=\sum_i(\widetilde D_i-E_p[\widetilde D_i])u_i
=\sum_i\widetilde D_i^c u_i.
\]

Squaring, taking the design expectation, and interchanging finite sums yields

\[
\begin{aligned}
\operatorname{Var}_p(L)
&=E_p\left[
  \left(\sum_i\widetilde D_i^c u_i\right)^2
  \right]\\
&=E_p\left[
  \sum_i\sum_j
  \widetilde D_i^c\widetilde D_j^c u_i u_j
  \right]\\
&=\sum_i\sum_j
  u_iE_p[\widetilde D_i^c\widetilde D_j^c]u_j\\
&=\boxed{u'\Sigma_Du}.
\end{aligned}
\]

This is the key continuous-treatment step, proved in Lean as
`FiniteDesign.variance_linearScore_eq_quad_covKernel`. It is simply the
variance formula for a linear combination, but retaining the entire kernel is
exactly what avoids an unjustified binary simplification.

The same identity also establishes positive semidefiniteness:

\[
a'\Sigma_Da
=\operatorname{Var}_p\left(\sum_i a_i\widetilde D_i\right)\ge0
\]

for every vector \(a\), provided \(p\) is a probability mass function.

## 7. Step 4: fixed and random denominators

### 7.1 Fixed denominator

Suppose

\[
S(\omega)=S
\]

for all assignment states. Then

\[
\hat\beta-\beta=S^{-1}L,
\]

so

\[
\boxed{
\operatorname{Var}_p(\hat\beta-\beta)
=S^{-2}u'\Sigma_Du.
}
\]

This is `FiniteDesign.variance_betaHatError_eq_designVariance_of_fixed_denom`.

### 7.2 Random denominator

For a general continuous assignment, \(S(\omega)\) will usually be random.
Pulling an observed or expected denominator outside the variance is then not
exact. Define instead the normalized treatment coordinate

\[
X_i(\omega)
=\frac{\widetilde D_i(\omega)}
       {\sum_j\widetilde D_j(\omega)^2}.
\]

The FWL identity becomes

\[
\hat\beta(\omega)-\beta=\sum_iX_i(\omega)u_i.
\]

Consequently,

\[
\boxed{
\operatorname{Var}_p(\hat\beta-\beta)
=u'\Sigma_Xu,
\qquad
\Sigma_X=\operatorname{Cov}_p(X).
}
\]

This is the exact random-denominator theorem
`FiniteDesign.variance_betaHatError_eq_designVariance_normalizedTreatment`.
The distinction is substantive: with a random denominator, the relevant kernel
is the covariance of \(\widetilde D/S(\omega)\), not the covariance of raw
\(\widetilde D\).

## 8. Step 5: the feasible design-covariance estimator

In the fixed-denominator case define

\[
\widehat V_{\mathrm{dcCCV}}
=S^{-2}\widehat u'\widehat\Sigma_D\widehat u.
\]

For the exact random-denominator formulation define

\[
\widehat V_{\mathrm{dcCCV}}
=\widehat u'\widehat\Sigma_X\widehat u.
\]

If the residual and covariance inputs are exact,

\[
\widehat u=u,\qquad
\widehat\Sigma_D=\Sigma_D
\]

or, in the random-denominator case,

\[
\widehat\Sigma_X=\Sigma_X,
\]

then substitution gives

\[
\boxed{
\widehat V_{\mathrm{dcCCV}}
=\operatorname{Var}_p(\hat\beta-\beta).
}
\]

The Lean theorems
`FiniteDesign.dcCCV_eq_finite_design_variance_of_ols_fixed_denom` and
`FiniteDesign.dcCCV_eq_finite_design_variance_of_ols` prove these two exact
statements.

Exactness is an oracle benchmark, not a claim that the assignment covariance is
identified from one observed treatment vector. A feasible application must
explain how \(\widehat\Sigma\) is obtained—for example, from a known
randomization rule, repeated comparable assignments, or a justified covariance
model.

## 9. Step 6: binary treatment is nested

For any real-valued treatment within cluster \(g\), define

\[
\Omega_g
=\frac{1}{n_g}\sum_i(D_{gi}-\bar D_g)^2.
\]

If \(D=W\in\{0,1\}\), then

\[
\Omega_g=\bar W_g(1-\bar W_g).
\]

The Lean theorem
`BinaryReduction.omegaResidualFin_eq_mean_mul_one_sub_mean` proves this identity
exactly. It shows that the continuous within-cluster second moment nests the
binary quantity used by AAIW.

This nesting result should be interpreted narrowly. It proves equality of the
cluster-level treatment-variation statistic in the binary special case. It
does **not** prove that

\[
\lambda_D
=1-q\frac{(E\Omega_g)^2}{E[\Omega_g^2]}
\]

or its sample analogue produces a valid continuous-treatment CCV estimator.
The archival, uncompiled file `more_lean.text` records a proposed argument that
such a weight lies in \([0,1]\) under nondegeneracy. Even if that convexity
argument is separately verified, it is not a design-variance or consistency
result. The current compiled proof therefore uses \(\widehat\Sigma\), not this
scalar weight.

## 10. Feasible asymptotic inference

Let

\[
\widehat{\mathrm{se}}_n
=\sqrt{\widehat V_{\mathrm{dcCCV},n}},
\qquad
\mathrm{se}_{D,n}
=\sqrt{V_{D,n}}.
\]

A high-level feasible theorem follows from four inputs:

1. **Design-studentized CLT**

   \[
   \frac{\hat\beta_n-\beta}{\mathrm{se}_{D,n}}
   \Rightarrow N(0,1).
   \]

2. **Asymptotic linearization**, if the CLT is stated for a score rather than
   directly for the estimator:

   \[
   \frac{\hat\beta_n-\beta}{\mathrm{se}_{D,n}}
   =Z_n+r_n,\qquad r_n=o_p(1).
   \]

3. **Residual and kernel consistency**, strong enough to imply

   \[
   \frac{\widehat V_{\mathrm{dcCCV},n}}{V_{D,n}}
   \xrightarrow{p}1.
   \]

4. **Nondegeneracy and measurability**:
   \(V_{D,n}>0\) and the feasible standard error is eventually nonzero.

For a fixed finite observation index, entrywise convergence
\(\widehat u_n\to u\) and
\(\widehat\Sigma_n\to\Sigma\) is enough because a finite quadratic form is a
continuous polynomial:

\[
\widehat u_n'\widehat\Sigma_n\widehat u_n
\longrightarrow u'\Sigma u.
\]

Under a strictly positive target variance, taking square roots and inverting
the ratio yields

\[
\frac{\mathrm{se}_{D,n}}{\widehat{\mathrm{se}}_n}
\xrightarrow{p}1.
\]

Finally,

\[
\frac{\hat\beta_n-\beta}{\widehat{\mathrm{se}}_n}
=
\frac{\hat\beta_n-\beta}{\mathrm{se}_{D,n}}
\frac{\mathrm{se}_{D,n}}{\widehat{\mathrm{se}}_n}.
\]

Slutsky's theorem gives

\[
\boxed{
\frac{\hat\beta_n-\beta}{\widehat{\mathrm{se}}_n}
\Rightarrow N(0,1).
}
\]

The last display is a product, despite its line break: the
design-studentized statistic is multiplied by the inverse standard-error ratio.
The Lean development proves this step using multiplication as a globally
continuous map. It then obtains confidence-interval coverage from the
portmanteau theorem when the limiting law assigns zero probability to the
interval boundary.

The relevant formal endpoints are
`Asymptotics.continuous_did_fe_dcCCV_studentized_tendstoInDistribution_of_structures`
and
`Asymptotics.continuous_did_fe_dcCCV_interval_coverage_tendsto_to_nominal_of_structures`.

## 11. What has and has not been proved

The current formalization establishes:

- exact FWL score algebra for an arbitrary real-valued residualized treatment;
- the robust-versus-cluster cross-product identity;
- the binary reduction
  \(\Omega_g=\bar W_g(1-\bar W_g)\);
- a heterogeneous-slope algebra in which OLS targets the
  \(\widetilde D_i^2\)-weighted average slope;
- the exact finite-design identity
  \(\operatorname{Var}(\widetilde D'u)=u'\Sigma_Du\);
- exact fixed- and random-denominator design variances;
- nonnegativity when the covariance kernel is positive semidefinite;
- consistency of a fixed-dimensional quadratic form from entrywise residual
  and kernel consistency;
- entrywise consistency of a sample-kernel mean under integrability,
  pairwise-independence, and identical-distribution assumptions; and
- Slutsky studentization and interval-coverage conclusions from a supplied CLT
  and standard-error consistency, including a separate iid-score
  specialization.

It does not yet establish:

- the projection step from a raw regression with controls to the residualized
  arrays used by the formal model;
- equality between the design-covariance estimator and AAIW's full binary CCV
  estimator;
- validity of the archival scalar continuous weight obtained by replacing
  \(\bar W_g(1-\bar W_g)\) with \(\Omega_g\);
- design variance or causal identification for nonlinear dose responses; the
  heterogeneous-slope theorem is algebraic and does not supply this result;
- consistency of a particular \(\widehat\Sigma\) from the primitives of a
  single administrative assignment mechanism;
- a growing-cluster triangular-array CLT analogous to AAIW's asymptotic
  sequence; or
- a derivation combining AAIW's cluster and unit sampling fractions with the
  continuous covariance kernel.

In particular, the formal asymptotic theorem keeps the observation type
\(\alpha\) finite and fixed. Its main structure-based endpoint packages the
score CLT as an assumption; the concrete iid specialization is not a clustered
AAIW-style CLT. A full continuous extension would need a triangular array
\(\alpha_k\), primitive clustered sampling and assignment conditions, and a
proof that those conditions imply both the score CLT and ratio consistency of
the chosen covariance-kernel estimator.

## 12. Map from the argument to compiled Lean theorems

| Proof step | Lean theorem | What is established |
| --- | --- | --- |
| Residualized score identity | `ObservationLevel.betaHat_error` | Exact scalar OLS error after residualization |
| Cluster-score expansion | `ClusterLevel.clusterVar_eq_robustVar_add_crossProductVar` | Cluster variance equals robust variance plus within-cluster cross-products |
| Binary nesting | `BinaryReduction.omegaResidualFin_eq_mean_mul_one_sub_mean` | \(\Omega_g=\bar W_g(1-\bar W_g)\) for binary treatment |
| Covariance-kernel identity | `FiniteDesign.variance_linearScore_eq_quad_covKernel` | \(\operatorname{Var}_p(D'u)=u'\operatorname{Cov}_p(D)u\) |
| Fixed denominator | `FiniteDesign.variance_betaHatError_eq_designVariance_of_fixed_denom` | Exact OLS design variance using \(\operatorname{Cov}_p(D)\) |
| Random denominator | `FiniteDesign.variance_betaHatError_eq_designVariance_normalizedTreatment` | Exact OLS design variance using \(\operatorname{Cov}_p(D/(D'D))\) |
| Oracle estimator equality | `FiniteDesign.dcCCV_eq_finite_design_variance_of_ols_fixed_denom` and `FiniteDesign.dcCCV_eq_finite_design_variance_of_ols` | Equality with the true finite-design variance when residuals and the kernel are exact |
| Feasible standard-error consistency | `Asymptotics.dcSE_inv_ratio_tendstoInMeasure_one_of_ae_pointwise` | Inverse standard-error ratio converges in probability to one under fixed-dimensional entrywise consistency |
| Studentization | `Asymptotics.continuous_did_fe_dcCCV_studentized_tendstoInDistribution_of_structures` | Feasible limit law from a supplied score CLT, linearization, and consistency assumptions |
| Coverage | `Asymptotics.continuous_did_fe_dcCCV_interval_coverage_tendsto_to_nominal_of_structures` | Interval coverage convergence under the boundary-null condition |

The full file compiles under Lean 4.32.0 and Mathlib 4.32.0. These theorem names
refer to the compiled development, not to the archival `.text` files.

## 13. Recommended statement of the contribution

The strongest claim supported by the current proofs is:

> We extend the design-variance algebra underlying the binary fixed-effects
> analysis of AAIW to arbitrary real-valued residualized treatment. The binary
> treatment-share reduction is replaced by the covariance kernel of the
> residualized treatment assignment. Under a constant-slope finite-design model,
> the resulting covariance-kernel sandwich equals the exact variance of OLS,
> using the covariance of raw residualized treatment when the OLS denominator is
> fixed and the covariance of denominator-normalized treatment otherwise.
> Feasible studentized inference follows under a score CLT, asymptotic
> linearization, and consistent estimation of the residual vector and assignment
> covariance kernel.

This formulation makes clear both what is generalized and what remains to be
proved before claiming a complete continuous-treatment counterpart to AAIW's
CCV estimator.

## References

Abadie, Alberto, Susan Athey, Guido W. Imbens, and Jeffrey M. Wooldridge. 2023.
“When Should You Adjust Standard Errors for Clustering?” *Quarterly Journal of
Economics* 138(1): 1–35.
[https://doi.org/10.1093/qje/qjac038](https://doi.org/10.1093/qje/qjac038).

Abadie, Alberto, Susan Athey, Guido W. Imbens, and Jeffrey M. Wooldridge. 2022.
Online Appendix to “When Should You Adjust Standard Errors for Clustering?”
[MIT-hosted paper and appendix](https://economics.mit.edu/sites/default/files/2022-09/When%20Should%20You%20Adjust%20Standard%20Errors%20for%20Clustering.pdf).
