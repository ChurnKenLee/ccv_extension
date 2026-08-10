#' Extract the 2SLS design from a fixest IV model
#'
#' Reconstructs the matrices in a two-stage least-squares fit.  If `X` is the
#' structural regressor matrix and `Q` contains the included exogenous
#' regressors and excluded instruments, the returned fitted regressor matrix is
#' `Xhat = Q (Q'Q)^(-1) Q'X`.  Fixed effects are removed with
#' [fixest::demean()] before these matrices are formed.
#'
#' @param fit A single instrumental-variables `fixest` model estimated by
#'   [fixest::feols()].
#' @param verify Whether to compare the reconstructed coefficient and residuals
#'   with the values stored by `fixest`.
#' @param tolerance Numerical tolerance used for rank and verification checks.
#' @param iterations Maximum iterations passed to [fixest::demean()].
#'
#' @return An object of class `ccv_iv_design` containing the residualized
#'   outcome `y`, structural regressors `X`, instruments `Q`, inverse instrument
#'   Gram matrix `W`, projected regressors `Xhat`, 2SLS denominator/Jacobian
#'   `A`, inverse bread, coefficients, and structural residuals.
#' @export
iv_design <- function(fit, verify = TRUE, tolerance = 1e-7,
                      iterations = 10000L) {
  .check_scalar_logical(verify, "verify")
  .check_positive_number(tolerance, "tolerance")
  .check_positive_integer(iterations, "iterations")
  .check_fixest_iv(fit)

  y <- .fixest_matrix(fit, "lhs")
  endo <- .fixest_matrix(fit, "iv.endo")
  rhs2 <- .fixest_matrix(fit, "iv.rhs2")
  Q <- .fixest_matrix(fit, "iv.rhs1")

  coefficient_names <- names(stats::coef(fit))
  if (is.null(coefficient_names) || !length(coefficient_names)) {
    stop("`fit` has no estimable second-stage coefficients.", call. = FALSE)
  }
  missing_rhs <- setdiff(coefficient_names, colnames(rhs2))
  if (length(missing_rhs)) {
    stop(
      "Could not align the second-stage design with fixest coefficients: ",
      paste(missing_rhs, collapse = ", "),
      ".",
      call. = FALSE
    )
  }

  # `iv.rhs2` has the exact coefficient ordering expected by fixest. Replace
  # each fitted endogenous column by its structural (unprojected) regressor.
  X <- rhs2[, coefficient_names, drop = FALSE]
  fitted_endo_names <- paste0("fit_", colnames(endo))
  missing_endo <- setdiff(fitted_endo_names, colnames(X))
  if (length(missing_endo)) {
    stop(
      "Could not align endogenous variables with second-stage coefficients: ",
      paste(missing_endo, collapse = ", "),
      ".",
      call. = FALSE
    )
  }
  for (column in seq_along(fitted_endo_names)) {
    X[, fitted_endo_names[[column]]] <- endo[, column]
  }

  y <- y[, 1L]
  n <- length(y)
  if (nrow(X) != n || nrow(Q) != n) {
    stop("fixest returned incompatible IV matrix dimensions.", call. = FALSE)
  }

  fe <- tryCatch(
    stats::model.matrix(fit, type = "fixef", as.df = TRUE),
    error = function(error) NULL
  )
  if (!is.null(fe)) {
    fixed_effect_formula <- paste(deparse(stats::formula(fit, type = "fixef")),
                                  collapse = " ")
    if (grepl("\\[", fixed_effect_formula)) {
      stop(
        "Fixed effects with varying slopes are not currently supported.",
        call. = FALSE
      )
    }
    combined <- cbind(y, X, Q)
    centered <- fixest::demean(
      X = combined,
      f = fe,
      notes = FALSE,
      iter = iterations,
      tol = tolerance,
      as.matrix = TRUE
    )
    y <- centered[, 1L]
    x_columns <- seq_len(ncol(X)) + 1L
    q_columns <- seq_len(ncol(Q)) + 1L + ncol(X)
    X <- centered[, x_columns, drop = FALSE]
    Q <- centered[, q_columns, drop = FALSE]
    colnames(X) <- coefficient_names
  }

  q_rank <- qr(Q, tol = tolerance)$rank
  if (q_rank < ncol(Q)) {
    stop("The residualized instrument matrix is rank deficient.", call. = FALSE)
  }

  q_gram <- crossprod(Q)
  W <- tryCatch(
    solve(q_gram),
    error = function(error) {
      stop("Could not invert the instrument Gram matrix `Q'Q`.", call. = FALSE)
    }
  )
  qtx <- crossprod(Q, X)
  Xhat <- Q %*% W %*% qtx
  A <- crossprod(Xhat, X)
  A <- (A + t(A)) / 2

  if (qr(A, tol = tolerance)$rank < ncol(X)) {
    stop(
      "The 2SLS denominator/Jacobian `X'P_Q X` is rank deficient.",
      call. = FALSE
    )
  }
  bread <- solve(A)
  bread <- (bread + t(bread)) / 2
  beta <- drop(bread %*% crossprod(Xhat, y))
  names(beta) <- coefficient_names
  dimnames(bread) <- list(coefficient_names, coefficient_names)
  colnames(Xhat) <- coefficient_names

  fixest_beta <- stats::coef(fit)[coefficient_names]
  residuals <- as.numeric(stats::residuals(fit))
  algebraic_residuals <- as.numeric(y - X %*% fixest_beta)
  coefficient_error <- max(abs(beta - fixest_beta))
  residual_error <- max(abs(residuals - algebraic_residuals))

  verification_tolerance <- max(100 * tolerance, 1e-6)
  if (verify && coefficient_error > verification_tolerance) {
    stop(
      "The reconstructed 2SLS coefficients differ from fixest by ",
      format(coefficient_error, scientific = TRUE),
      ".",
      call. = FALSE
    )
  }
  if (verify && residual_error > verification_tolerance) {
    stop(
      "The reconstructed structural residuals differ from fixest by ",
      format(residual_error, scientific = TRUE),
      ".",
      call. = FALSE
    )
  }

  result <- list(
    y = y,
    X = X,
    Q = Q,
    W = W,
    Xhat = Xhat,
    A = A,
    bread = bread,
    coefficients = beta,
    fixest_coefficients = fixest_beta,
    residuals = residuals,
    coefficient_error = coefficient_error,
    residual_error = residual_error,
    nobs = n,
    ncoef = ncol(X),
    ninstruments = ncol(Q),
    coefficient_names = coefficient_names,
    has_fixed_effects = !is.null(fe)
  )
  class(result) <- "ccv_iv_design"
  result
}

#' @export
print.ccv_iv_design <- function(x, ...) {
  cat("2SLS design reconstructed from a fixest IV model\n")
  cat("  observations: ", x$nobs, "\n", sep = "")
  cat("  coefficients: ", x$ncoef, "\n", sep = "")
  cat("  instrument columns: ", x$ninstruments, "\n", sep = "")
  cat("  fixed effects residualized: ", x$has_fixed_effects, "\n", sep = "")
  cat("  max coefficient reconstruction error: ",
      format(x$coefficient_error, scientific = TRUE), "\n", sep = "")
  invisible(x)
}

#' Compute a 2SLS covariance matrix for a fixest IV model
#'
#' Uses the projected-regressor sandwich
#' `B Xhat' Omega Xhat B'`, where
#' `B = (X' P_Q X)^(-1)` and `Xhat = P_Q X`.  This is the matrix analogue of
#' the scalar IV identity formalized in `Lean/ContinuousCCV.lean`.
#'
#' @param fit A `fixest` IV model or an object returned by [iv_design()].
#' @param type Covariance type: `"HC1"` (default), `"HC0"`, `"iid"`, or
#'   `"cluster"`.
#' @param cluster For one-way clustering, an estimation-sample vector, a column
#'   name, or a one-sided formula evaluated in [fixest::fixest_data()].
#' @param small_sample For clustered covariance, apply the conventional
#'   `G/(G-1) * (n-1)/(n-K)` CR1 correction.  Set to `FALSE` for CR0.
#' @param verify Passed to [iv_design()] when `fit` is a `fixest` model.
#' @param tolerance Passed to [iv_design()].
#'
#' @return A named covariance matrix compatible with `summary.fixest(vcov = )`.
#' @export
vcov_iv <- function(fit, type = "HC1", cluster = NULL,
                    small_sample = TRUE, verify = TRUE,
                    tolerance = 1e-7) {
  .check_scalar_logical(small_sample, "small_sample")
  .check_scalar_logical(verify, "verify")
  type <- toupper(.check_scalar_character(type, "type"))
  allowed <- c("HC1", "HC0", "IID", "CLUSTER")
  if (!type %in% allowed) {
    stop(
      "`type` must be one of ", paste(allowed, collapse = ", "), ".",
      call. = FALSE
    )
  }

  original_fit <- if (inherits(fit, "fixest")) fit else NULL
  design <- if (inherits(fit, "ccv_iv_design")) {
    fit
  } else {
    iv_design(fit, verify = verify, tolerance = tolerance)
  }

  n <- design$nobs
  K <- design$ncoef
  if (n <= K) {
    stop("The covariance requires more observations than coefficients.",
         call. = FALSE)
  }

  if (type == "IID") {
    sigma2 <- sum(design$residuals^2) / (n - K)
    covariance <- sigma2 * design$bread
    covariance_label <- "CCV IV iid"
  } else {
    scores <- sweep(design$Xhat, 1L, design$residuals, `*`)
    if (type == "CLUSTER") {
      groups <- .resolve_cluster(cluster, original_fit, n)
      G <- nlevels(groups)
      if (G < 2L) {
        stop("Cluster covariance requires at least two clusters.", call. = FALSE)
      }
      cluster_scores <- rowsum(scores, groups, reorder = FALSE)
      meat <- crossprod(cluster_scores)
      correction <- if (small_sample) {
        (G / (G - 1)) * ((n - 1) / (n - K))
      } else {
        1
      }
      meat <- correction * meat
      covariance_label <- if (small_sample) "CCV IV cluster (CR1)" else
        "CCV IV cluster (CR0)"
    } else {
      meat <- crossprod(scores)
      if (type == "HC1") {
        meat <- (n / (n - K)) * meat
      }
      covariance_label <- paste("CCV IV", type)
    }
    covariance <- design$bread %*% meat %*% t(design$bread)
  }

  covariance <- (covariance + t(covariance)) / 2
  dimnames(covariance) <- list(design$coefficient_names,
                               design$coefficient_names)
  attr(covariance, "type") <- covariance_label
  covariance
}

#' Standard errors from a fixest IV sandwich
#'
#' @inheritParams vcov_iv
#' @return A named numeric vector of standard errors.
#' @export
iv_se <- function(fit, type = "HC1", cluster = NULL,
                  small_sample = TRUE, verify = TRUE,
                  tolerance = 1e-7) {
  covariance <- vcov_iv(
    fit = fit,
    type = type,
    cluster = cluster,
    small_sample = small_sample,
    verify = verify,
    tolerance = tolerance
  )
  variances <- diag(covariance)
  if (any(variances < -sqrt(.Machine$double.eps))) {
    warning("The covariance matrix has a negative diagonal entry.",
            call. = FALSE)
  }
  result <- sqrt(pmax(variances, 0))
  names(result) <- rownames(covariance)
  result
}

.check_fixest_iv <- function(fit) {
  if (!inherits(fit, "fixest") || inherits(fit, "fixest_multi")) {
    stop("`fit` must be a single fixest model.", call. = FALSE)
  }
  iv_formula <- tryCatch(
    stats::formula(fit, type = "iv"),
    error = function(error) NULL
  )
  if (is.null(iv_formula)) {
    stop("`fit` must be an instrumental-variables fixest model.", call. = FALSE)
  }
  model_weights <- tryCatch(stats::weights(fit), error = function(error) NULL)
  if (!is.null(model_weights) && length(model_weights)) {
    stop("Weighted fixest IV models are not currently supported.", call. = FALSE)
  }
  invisible(TRUE)
}

.fixest_matrix <- function(fit, type) {
  value <- tryCatch(
    stats::model.matrix(fit, type = type, as.matrix = TRUE,
                        collin.rm = TRUE),
    error = function(error) {
      stop(
        "Could not extract fixest model matrix `", type, "`: ",
        conditionMessage(error),
        call. = FALSE
      )
    }
  )
  if (is.null(dim(value))) {
    value <- matrix(value, ncol = 1L)
  }
  storage.mode(value) <- "double"
  if (is.null(colnames(value))) {
    colnames(value) <- type
  }
  value
}

.resolve_cluster <- function(cluster, fit, n) {
  if (is.null(cluster)) {
    stop("`cluster` is required when `type = \"cluster\"`.", call. = FALSE)
  }
  if (inherits(cluster, "formula")) {
    if (is.null(fit)) {
      stop("A cluster formula requires the original fixest model.",
           call. = FALSE)
    }
    data <- fixest::fixest_data(fit, sample = "estimation")
    frame <- stats::model.frame(cluster, data = data,
                                na.action = stats::na.pass)
    if (ncol(frame) != 1L) {
      stop("Only one-way cluster formulas are supported.", call. = FALSE)
    }
    cluster <- frame[[1L]]
  } else if (is.character(cluster) && length(cluster) == 1L) {
    if (is.null(fit)) {
      stop("A cluster column name requires the original fixest model.",
           call. = FALSE)
    }
    data <- fixest::fixest_data(fit, sample = "estimation")
    if (!cluster %in% names(data)) {
      stop("Cluster column `", cluster, "` was not found.", call. = FALSE)
    }
    cluster <- data[[cluster]]
  }
  if (!is.atomic(cluster) || is.matrix(cluster) || length(cluster) != n) {
    stop("`cluster` must identify one cluster for each estimation observation.",
         call. = FALSE)
  }
  if (anyNA(cluster)) {
    stop("`cluster` cannot contain missing values.", call. = FALSE)
  }
  droplevels(factor(cluster))
}

.check_scalar_logical <- function(value, name) {
  if (!is.logical(value) || length(value) != 1L || is.na(value)) {
    stop("`", name, "` must be TRUE or FALSE.", call. = FALSE)
  }
  invisible(value)
}

.check_scalar_character <- function(value, name) {
  if (!is.character(value) || length(value) != 1L || is.na(value) ||
      !nzchar(value)) {
    stop("`", name, "` must be a nonempty character scalar.", call. = FALSE)
  }
  value
}

.check_positive_number <- function(value, name) {
  if (!is.numeric(value) || length(value) != 1L || !is.finite(value) ||
      value <= 0) {
    stop("`", name, "` must be a positive finite number.", call. = FALSE)
  }
  invisible(value)
}

.check_positive_integer <- function(value, name) {
  if (!is.numeric(value) || length(value) != 1L || is.na(value) ||
      value < 1 || value != as.integer(value)) {
    stop("`", name, "` must be a positive integer.", call. = FALSE)
  }
  invisible(value)
}

