{ lib, pkgs, ... }:

let
  # System libraries commonly required when CRAN packages are compiled from
  # source (for example, tidyverse, ragg, and xml2). These are not R packages.
  rNativeDeps = with pkgs; [
    cmake
    curl
    fontconfig
    freetype
    fribidi
    harfbuzz
    libjpeg
    libpng
    libtiff
    libuv
    libwebp
    libxml2
    openssl
    gdal
    geos
    proj
    sqlite
    udunits
    zlib
    zstd
  ];
in
{
  # Positron needs the plain R launcher on PATH. All R packages, including
  # renv itself after initialization, belong to the project-local renv library.
  # Mixing rPackages into R_LIBS_SITE defeats renv's isolation and can load a
  # package compiled for a different R ABI.
  packages = [
    pkgs.R
    pkgs.gfortran
  ]
  ++ rNativeDeps;

  # pkg-config finds headers at build time; the loader needs the same libraries
  # at install and runtime. Retain the NVIDIA driver path for GPU projects.
  env = {
    # renv 1.2 defaults project libraries to the user cache. Keep this
    # repository self-contained and leave only the shared package cache under
    # the user's cache directory.
    RENV_PATHS_LIBRARY_ROOT = "./renv/library";
    PKG_CONFIG_PATH = lib.makeSearchPathOutput "dev" "lib/pkgconfig" rNativeDeps;
    LD_LIBRARY_PATH = "${lib.makeLibraryPath rNativeDeps}:/run/opengl-driver/lib";
    # Nix's udunits package does not ship a pkg-config file. The CRAN `units`
    # configure script explicitly supports these two variables.
    UDUNITS2_INCLUDE = "${pkgs.udunits}/include";
    UDUNITS2_LIBS = "-L${pkgs.udunits}/lib -ludunits2";
    # Polars writes Parquet with zstd by default. Ensure source installs of the
    # R arrow package can read those files.
    ARROW_WITH_ZSTD = "ON";
  };

  scripts.r-renv-restore = {
    description = "Restore R packages from renv.lock";
    exec = ''
      R --quiet -e 'renv::restore(prompt = FALSE)'
    '';
  };

  scripts.r-test = {
    description = "Run the ccvproof testthat suite in the renv library";
    exec = ''
      R --quiet -e 'testthat::test_local()'
    '';
  };
}
