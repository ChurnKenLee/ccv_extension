test_that("the reconstructed overidentified 2SLS design matches fixest", {
  data <- make_iv_data()
  fit <- fixest::feols(
    y ~ x | endogenous ~ z1 + z2,
    data = data,
    data.save = TRUE
  )

  design <- iv_design(fit)

  expect_s3_class(design, "ccv_iv_design")
  expect_equal(design$coefficients, stats::coef(fit), tolerance = 1e-8)
  expect_equal(design$residuals,
               as.numeric(stats::residuals(fit)), tolerance = 1e-10)
  expect_equal(design$Xhat,
               design$Q %*% design$W %*% crossprod(design$Q, design$X),
               tolerance = 1e-10)
  expect_equal(design$A, crossprod(design$Xhat, design$X),
               tolerance = 1e-8)
  expect_lt(design$coefficient_error, 1e-8)
})

test_that("fixed effects and estimation-sample missing values are handled", {
  data <- make_iv_data()
  data$y[c(3, 17)] <- NA_real_
  fit <- fixest::feols(
    y ~ x | group | endogenous ~ z1 + z2,
    data = data,
    data.save = TRUE
  )

  design <- iv_design(fit)

  expect_true(design$has_fixed_effects)
  expect_equal(design$nobs, stats::nobs(fit))
  expect_equal(design$coefficients, stats::coef(fit), tolerance = 1e-6)
  expect_lt(design$residual_error, 1e-6)
})

test_that("multiple endogenous regressors use the full 2SLS matrix sandwich", {
  set.seed(47)
  n <- 600L
  data <- data.frame(
    x = rnorm(n),
    z1 = rnorm(n),
    z2 = rnorm(n),
    z3 = rnorm(n)
  )
  v1 <- rnorm(n)
  v2 <- rnorm(n)
  data$endogenous1 <- 0.8 * data$z1 + 0.2 * data$z3 +
    0.3 * data$x + v1
  data$endogenous2 <- -0.7 * data$z2 + 0.4 * data$z3 -
    0.1 * data$x + v2
  data$y <- 1.4 * data$endogenous1 - 0.8 * data$endogenous2 +
    0.5 * data$x + 0.4 * v1 - 0.3 * v2 + rnorm(n)
  fit <- fixest::feols(
    y ~ x | endogenous1 + endogenous2 ~ z1 + z2 + z3,
    data
  )

  design <- iv_design(fit)
  expected_hc0 <- stats::vcov(
    fit, vcov = "hetero", ssc = ssc_none()
  )

  expect_equal(design$coefficients, stats::coef(fit), tolerance = 1e-8)
  expect_equal(vcov_iv(fit, "HC0"), expected_hc0, tolerance = 1e-8,
               ignore_attr = TRUE)
})

test_that("unsupported model classes fail loudly", {
  data <- make_iv_data()
  ols <- fixest::feols(y ~ x, data)
  weighted <- fixest::feols(
    y ~ x | endogenous ~ z1 + z2,
    data,
    weights = ~ abs(x) + 1
  )

  expect_error(iv_design(ols), "instrumental-variables")
  expect_error(iv_design(weighted), "Weighted")
  expect_error(iv_design(list()), "single fixest")
})
