# Claims audit — what the kernel checks, and what it does not

Date: 2026-12-25. Scope: the three libraries at this commit, Lean `v4.33.1`, no Mathlib.
Companion files: `docs/THEOREM_INVENTORY.md` (generated), `scripts/AxiomAudit.lean`,
`docs/LITERATURE_REVIEW.md`.

## 1. What was measured

| Check | Command | Result |
|---|---|---|
| Build | `lake build` | 43 jobs, 0 errors |
| Axioms | `lake env lean scripts/AxiomAudit.lean` | 366 theorem constants (source theorems plus the ones Lean generates for structures); 250 axiom-free; axioms used: `propext`, `Classical.choice`, `Quot.sound`; 0 declared `axiom`; 0 violations (so no `sorryAx`) |
| Inventory | `python3 scripts/theorem_inventory.py` | 192 source theorems; 100 closed numerical instances; 95 closed by a single `decide` or `rfl` |

The words `sorry` and `admit` occur in the sources only inside docstrings.

## 2. Reading the result

The kernel certifies each **statement as written**. It does not certify that the
statement means what its docstring says. In this repository the gap between the two is
large, and that is the main thing a reader should know:

1. **No geometric object is defined.** There is no manifold, no K3 surface, no
   Calabi–Yau, no vector bundle, no modular form, no group `M₂₄`. Mathlib itself has no
   differential forms on manifolds, de Rham cohomology, Chern classes or K3 surfaces
   (see the literature review), and this repository does not use Mathlib at all.
2. **About half the theorems are arithmetic on literals.** Example:
   `k3_euler_characteristic : K3BettiSum 1 0 22 0 1 = 24` proves `1 - 0 + 22 - 0 + 1 = 24`.
   The Betti numbers are typed in; nothing derives them from a surface.
3. **Several "physics" theorems hold by unfolding a definition.**
   `sen_conjecture_k_theory_conservation` is `rfl`: `condenseTachyon` is defined to return
   the K-theory class, so the conclusion restates the definition. It is not evidence for
   Sen's conjecture.
4. **Conjectures are not proved.** The swampland distance, de Sitter and weak-gravity
   statements are inequalities between chosen integers. The underlying conjectures remain
   conjectures.
5. **Mathieu moonshine is not formalized.** `MathieuRigidity` checks `90 = 45 + 45`,
   `462 = 231 + 231`, `1540 = 770 + 770` and arithmetic around `77/60`. The numbers
   45, 231, 770 are dimensions of `M₂₄` irreducibles and the decomposition is the
   Eguchi–Ooguri–Tachikawa observation (arXiv:1004.0956), but neither the group nor its
   characters nor the elliptic genus is defined here. The ratio `R_BPS = 77/60` is a
   quantity of this project; no external source for it was located.

## 3. Specific findings

| # | Location | Finding | Status |
|---|---|---|---|
| C1 | `GeneralizedGeometry.btwist_preserves_eta` | Docstring states `(e^B)ᵀ η e^B = η`. The theorem checks the two off-diagonal entries only; the diagonal entry is `2b`. In this `D = 1` model the statement in the docstring is false for `b ≠ 0`. | Negative control added: `ODDIntegerClassification.btwist_isODD_iff` (`IsODD (BTwist b) ↔ b = 0`); docstring annotated. Correct antisymmetric B-shift in `D = 2`: `OddMetricInvariance.eta2_bShear_invariant`. |
| C2 | `GeneralizedGeometry.gen_metric_duality`, `TDualityBuscher.t_duality_congruence` | Both take the hypothesis `g = 1` / `H = GenMetric 1 1`: one instance, the self-dual point. | General statements added: `genMetric_coset_iff` (coset condition iff `g·g' = 1`) and `t_duality_congruence_general` (`σ₁ᵀ diag(g,g') σ₁ = diag(g',g)` for all `g, g'`). |
| C3 | `IsODD` | Only `σ₁` was shown to be a member. | `isODD_classification`: `O(1,1;ℤ) = {±1, ±σ₁}`, with closure, determinant and involution corollaries. |
| C4 | Docstrings in 12 files | Wording "**Kernel Certified:** 0 sorry, 0 admit" beside a physical claim. The count is true; "certified" invites reading it as a certificate of the physics. | Left as is in files shared with LeanMaster (to keep the sync a pure copy); the wording LeanMaster now uses elsewhere is "certifies the statement, not its meaning". Proposed for upstream. |
| C5 | `README.md` | "100% Certified (136/136 Theorems)", "The First Machine-Verified Formalization of String Theory Foundations…". | Replaced by a scoped status section. The count is now measured (192), and "first formalization" is withdrawn: nothing here formalizes those theories. |
| C6 | Bridge modules (`FluidDynamics`, `ModularForms`, `PhysLib`, `Quantum`, `StatisticalLearning`) | Names suggest links to Navier–Stokes, Fermat/modularity, Physlib. They contain integer identities; no import of, or statement about, those libraries or theorems. | Documented here; no change. |
| C7 | Integer model | Radii, couplings and metrics are integers, so `g·g⁻¹ = 1` admits only `g = ±1` (`genMetric_coset_int`). Any statement about a general radius needs `ℚ` or `ℝ`. | Documented; see roadmap. |

## 4. What the repository can credibly claim

- A set of machine-checked finite identities used in the string literature
  (tadpole bookkeeping, Betti/Hodge arithmetic, dimension sums), with their sources.
- A small, fully quantified algebra of `O(1,1;ℤ)` and of an `O(2,2;ℤ)` pairing:
  classification, closure, T-duality exchange, B-shear invariance, with negative controls.
- Zero `sorry`, zero declared axioms, standard axioms only, re-checked in CI.

It cannot claim to have formalized K3 surfaces, double field theory, mirror symmetry,
moonshine, or any swampland conjecture.

## 5. Roadmap (in order of value per effort)

1. Move the algebra to `ℚ` (core `Rat`) so that `R ↔ α'/R` is stated for every radius.
2. `O(d,d;ℤ)` for general `d` as matrices over `Fin d`, with the generators
   (GL(d), B-shifts, factorized dualities) and their relations.
3. Narain lattice `II_{d,d}`: evenness and self-duality of the pairing — pure integer
   linear algebra, provable without Mathlib.
4. A Mathlib-based sibling library for anything geometric, reusing Physlib (index
   notation), LeanVOA (vertex algebras) and the constructive ATLAS (`M₂₄`).
5. Follow the `gbdl/ds-frontier` pattern for any physics claim: list the checked
   sub-statements, print the axiom report, state physical inputs as hypotheses.
