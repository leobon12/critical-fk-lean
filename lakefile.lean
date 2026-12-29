import Lake
open Lake DSL

package critical_fk

/-- *Quantum Loewner evolution*. It brings, at the commits which it names, `mating-of-trees-lean`, `Imaginary-Geometry-dev` and Mathlib. -/
require quantum_loewner_evolution from git
  "https://github.com/leobon12/quantum-loewner-evolution-lean.git" @ "b8e77421b73db701cbb5b0f6207b02f05cb6fac0"

/-- The LQG metric up to and including the critical point, Gaussian multiplicative chaos, *Imaginary Geometry* I, the quantum zipper and others.
This commit counts for all packages; the libraries above name an earlier one. -/
require «lean-formalizations» from git
  "https://github.com/leobon12/lean-formalizations.git" @ "bd7b80b59a02339db6a885f3b9e4f8a2eed80922"

/-- All files of the folder `CriticalFK`. -/
@[default_target]
lean_lib CriticalFK where
  globs := #[.submodules `CriticalFK]
