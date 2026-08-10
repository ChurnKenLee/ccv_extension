test_that("HC0, HC1, and iid covariances agree with fixest", {
  data <- make_iv_data()
  fit <- fixest::feols(
    y ~ x | endogenous ~ z1 + z2,
    data = data,
    data.save = TRUE
  )

  actual_hc0 <- unclass(vcov_iv(fit, "HC0"))
  expected_hc0 <- unclass(stats::vcov(
    fit, vcov = "hetero", ssc = ssc_none()
  ))
  expect_equal(actual_hc0, expected_hc0, tolerance = 1e-8,
               ignore_attr = TRUE)

  actual_hc1 <- unclass(vcov_iv(fit, "HC1"))
  expected_hc1 <- unclass(stats::vcov(
    fit,
    vcov = "hetero",
    ssc = fixest::ssc(K.adj = TRUE, K.fixef = "none", G.adj = FALSE)
  ))
  expect_equal(actual_hc1, expected_hc1, tolerance = 1e-8,
               ignore_attr = TRUE)

  actual_iid <- unclass(vcov_iv(fit, "iid"))
  expected_iid <- unclass(stats::vcov(
    fit,
    vcov = "iid",
    ssc = fixest::ssc(K.adj = TRUE, K.fixef = "none")
  ))
  expect_equal(actual_iid, expected_iid, tolerance = 1e-8,
               ignore_attr = TRUE)
})

test_that("one-way CR0 and CR1 covariances agree with fixest", {
  data <- make_iv_data()
  fit <- fixest::feols(
    y ~ x | group | endogenous ~ z1 + z2,
    data = data,
    data.save = TRUE
  )

  actual_cr0 <- unclass(vcov_iv(
    fit, type = "cluster", cluster = ~ group, small_sample = FALSE
  ))
  expected_cr0 <- unclass(stats::vcov(
    fit,
    vcov = ~ group,
    ssc = ssc_none()
  ))
  expect_equal(actual_cr0, expected_cr0, tolerance = 1e-6,
               ignore_attr = TRUE)

  actual_cr1 <- unclass(vcov_iv(
    fit, type = "cluster", cluster = "group", small_sample = TRUE
  ))
  expected_cr1 <- unclass(stats::vcov(
    fit,
    vcov = ~ group,
    ssc = fixest::ssc(K.adj = TRUE, K.fixef = "none", G.adj = TRUE,
                      G.df = "conventional")
  ))
  expect_equal(actual_cr1, expected_cr1, tolerance = 1e-6,
               ignore_attr = TRUE)
})

test_that("the covariance function integrates with summary.fixest", {
  data <- make_iv_data()
  fit <- fixest::feols(
    y ~ x | endogenous ~ z1 + z2,
    data = data,
    data.save = TRUE
  )

  summarized <- summary(fit, vcov = vcov_iv)
  expect_equal(
    as.numeric(fixest::se(summarized)),
    as.numeric(iv_se(fit)),
    tolerance = 1e-8
  )
  expect_equal(names(iv_se(fit)), names(stats::coef(fit)))
})

test_that("cluster inputs are validated", {
  data <- make_iv_data()
  fit <- fixest::feols(y ~ x | endogenous ~ z1 + z2, data)

  expect_error(vcov_iv(fit, "cluster"), "cluster.*required")
  expect_error(vcov_iv(fit, "cluster", rep(1, nrow(data))),
               "at least two")
  expect_error(vcov_iv(fit, "cluster", ~ group + row_id),
               "one-way")
})
