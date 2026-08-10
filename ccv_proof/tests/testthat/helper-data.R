make_iv_data <- function(n_groups = 24L, observations_per_group = 20L,
                         seed = 20260805L) {
  set.seed(seed)
  n <- n_groups * observations_per_group
  group <- rep(seq_len(n_groups), each = observations_per_group)
  x <- rnorm(n)
  z1 <- rnorm(n)
  z2 <- rnorm(n)
  first_stage_error <- rnorm(n)
  structural_error <- 0.6 * first_stage_error + rnorm(n)
  group_effect <- rep(rnorm(n_groups), each = observations_per_group)
  endogenous <- 0.8 * z1 + 0.45 * z2 + 0.35 * x + first_stage_error
  y <- 1.7 * endogenous + 0.5 * x + group_effect + structural_error
  data.frame(y, x, endogenous, z1, z2, group, row_id = seq_len(n))
}

ssc_none <- function() {
  fixest::ssc(K.adj = FALSE, K.fixef = "none", G.adj = FALSE,
              G.df = "conventional")
}

