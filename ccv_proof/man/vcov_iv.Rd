\name{vcov_iv}
\alias{vcov_iv}
\alias{iv_se}
\title{2SLS Covariance Sandwiches for fixest IV Models}
\usage{
vcov_iv(fit, type = "HC1", cluster = NULL, small_sample = TRUE,
  verify = TRUE, tolerance = 1e-7)

iv_se(fit, type = "HC1", cluster = NULL, small_sample = TRUE,
  verify = TRUE, tolerance = 1e-7)
}
\arguments{
  \item{fit}{A fixest IV model or an object returned by \code{iv_design()}.}
  \item{type}{One of \code{"HC1"}, \code{"HC0"}, \code{"iid"}, or
  \code{"cluster"}.}
  \item{cluster}{An estimation-sample vector, column name, or one-sided formula
  for one-way clustering.}
  \item{small_sample}{Apply the conventional CR1 cluster correction.}
  \item{verify}{Verify the reconstructed design against fixest.}
  \item{tolerance}{Positive numerical tolerance.}
}
\value{\code{vcov_iv()} returns a named covariance matrix. \code{iv_se()}
returns its named standard errors.}
\description{
Computes the projected-regressor 2SLS sandwich
\eqn{B\hat X'\Omega\hat X B'}, where
\eqn{B=(X'P_QX)^{-1}}.
}

