\name{iv_design}
\alias{iv_design}
\alias{print.ccv_iv_design}
\title{Extract the 2SLS Design from a fixest IV Model}
\usage{
iv_design(fit, verify = TRUE, tolerance = 1e-7, iterations = 10000L)
}
\arguments{
  \item{fit}{A single instrumental-variables \code{fixest} model.}
  \item{verify}{Compare reconstructed coefficients and residuals with fixest.}
  \item{tolerance}{Positive numerical tolerance.}
  \item{iterations}{Maximum fixed-effect demeaning iterations.}
}
\value{An object of class \code{ccv_iv_design} containing residualized 2SLS
design matrices, coefficients, bread, and residuals.}
\description{
Reconstructs \eqn{\hat X = Q(Q'Q)^{-1}Q'X} from the public fixest IV model
matrix API. Ordinary fixed effects are removed before forming the matrices.
}

