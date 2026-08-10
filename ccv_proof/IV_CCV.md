# IV CCV: intuition and math

## The main idea

Instrumental variables use only the part of an endogenous regressor that can be
predicted by the instruments. Therefore, an observation's contribution to the
IV covariance is based on its **projected regressor**, not its raw endogenous
regressor.

In one line:

\[
X \longrightarrow \widehat X=P_QX,
\]

where \(X\) is the structural regressor matrix, \(Q\) contains the instruments
and included exogenous variables, and

\[
P_Q=Q(Q'Q)^{-1}Q'.
\]

Intuitively, \(\widehat X\) is the variation in \(X\) that the instruments can
explain. That is the variation that identifies the IV coefficient, so it is
also the variation that must enter the IV score and covariance calculation.

## The 2SLS error identity

Start with the structural equation

\[
y=X\beta+u.
\]

Define

\[
\widehat X=P_QX,
\qquad
A=X'P_QX=\widehat X'X,
\qquad
B=A^{-1}.
\]

The 2SLS estimator is

\[
\widehat\beta=B\widehat X'y.
\]

Substituting \(y=X\beta+u\) gives the exact finite-sample identity

\[
\boxed{
\widehat\beta-\beta=B\widehat X'u.
}
\]

This is the key step. In OLS, the observation-level score is based on
\(x_i u_i\). In IV, it is based on

\[
\widehat x_i u_i.
\]

The raw endogenous variation that cannot be explained by the instruments does
not enter the IV score directly.

## The IV covariance sandwich

Let

\[
\Omega=\operatorname{Cov}(u)
\]

describe the covariance of the structural errors. The IV covariance is

\[
\boxed{
\operatorname{Var}(\widehat\beta)
=B\widehat X'\Omega\widehat X B'.
}
\]

This is the usual sandwich structure:

- \(B=(X'P_QX)^{-1}\) is the bread;
- \(\widehat X'\Omega\widehat X\) is the meat;
- the bread appears on both sides of the meat.

The same expression can be written in instrument space. With
\(W=(Q'Q)^{-1}\),

\[
B X'QW\left(Q'\Omega Q\right)WQ'X B'.
\]

The Lean proof shows that the projected-regressor and instrument-space forms
are equivalent.

## HC and clustered estimators

In practice, \(u\) and \(\Omega\) are unknown, so the package uses the fitted
structural residuals \(\widehat u_i\).

For HC0, the meat is

\[
\widehat M_{\mathrm{HC0}}
=\sum_i \widehat x_i\widehat x_i'\widehat u_i^2,
\]

and

\[
\widehat V_{\mathrm{HC0}}=B\widehat M_{\mathrm{HC0}}B'.
\]

HC1 multiplies the HC0 meat by \(n/(n-K)\).

For one-way clustering, first sum the IV scores within each cluster:

\[
s_g=\sum_{i\in g}\widehat x_i\widehat u_i.
\]

The cluster meat and covariance are then

\[
\widehat M_{\mathrm{cluster}}=\sum_g s_gs_g',
\qquad
\widehat V_{\mathrm{cluster}}
=B\widehat M_{\mathrm{cluster}}B'.
\]

This retains all score cross-products between observations in the same cluster.
CR1 additionally applies the finite-sample correction

\[
\frac{G}{G-1}\frac{n-1}{n-K}.
\]

## Fixed effects

With fixed effects, the outcome, structural regressors, and instruments are
first residualized with respect to the fixed effects. The projection and
sandwich calculations are then applied to those residualized variables. This
is the IV version of using the Frisch--Waugh--Lovell theorem before computing
the covariance.

## What the current package implements

The `ccvproof` package reconstructs \(Q\), \(X\), \(\widehat X\), \(A\), and
\(B\) from a `fixest::feols()` IV model. It implements:

- homoskedastic (`"iid"`) covariance;
- heteroskedastic HC0 and HC1 covariance;
- one-way cluster CR0 and CR1 covariance;
- multiple endogenous regressors and overidentified models;
- ordinary fixed effects.

For example:

```r
fit <- fixest::feols(
  outcome ~ control | firm + year | endogenous ~ instrument1 + instrument2,
  data = data,
  data.save = TRUE
)

# HC1
ccvproof::vcov_iv(fit)

# One-way clustered CR1
ccvproof::vcov_iv(fit, type = "cluster", cluster = ~ firm)

# Use the covariance function directly in fixest
summary(fit, vcov = ccvproof::vcov_iv)
```

## Interpretation and limits

The covariance identity is algebraic. It requires the 2SLS denominator to be
invertible, but the identity alone does not establish that the instruments are
valid. A causal or consistent IV interpretation also requires relevance,
exclusion, and exogeneity. Weak instruments can make the bread large and make
ordinary Wald inference unreliable.

The current R package implements the IV sandwich at the core of the CCV
extension. It does not yet estimate the full AAIW causal-cluster-variance
weighting rule or a treatment-assignment covariance kernel from a known
experimental design. A fully design-based IV CCV would replace the generic
IID, diagonal-HC, or cluster-block covariance estimate with the covariance
kernel implied by the actual sampling and assignment mechanism.
