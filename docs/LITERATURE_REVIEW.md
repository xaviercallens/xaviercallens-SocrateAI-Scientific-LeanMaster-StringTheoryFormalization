# Complementary literature review

Date: 2026-12-25. Every entry in sections 1–4 was confirmed by opening the page given in
the last column on that date. Section 5 lists items that could not be confirmed and must
not be cited from this document.

## 1. Formalization of physics in proof assistants

| Reference | What it establishes | Relevance here | Verified at |
|---|---|---|---|
| J. Tooby-Smith, "HepLean: Digitalising high energy physics", arXiv:2405.08863 | Lean 4 library for high-energy physics (CKM, anomaly cancellation, Higgs) | Positioning, conventions | arxiv.org/abs/2405.08863 |
| Physlib (formerly PhysLean / HepLean), `leanprover-community/physlib` | Community Lean 4 physics library; 20 areas including QFT, Relativity, Cosmology, StringTheory | Reuse target for a Mathlib-based sibling | github.com/leanprover-community/physlib |
| `Physlib/StringTheory/` | Only `FTheory/SU5` and a `Basic.lean` whose docstring reads "This directory is currently a place holder." | No T-duality, DFT, K3, swampland or tachyon content exists there | same repo, `Physlib/StringTheory` |
| J. Tooby-Smith, "Formalization of physics index notation in Lean 4", arXiv:2411.07667 | Verified tensor index notation | Buscher rules, generalized metric | arxiv.org/abs/2411.07667 |
| J. Tooby-Smith, "Digitalizing Wick's theorem", arXiv:2505.07939 | Wick's theorem formalized | QFT background | arxiv.org/abs/2505.07939 |
| J. Tooby-Smith, "Formalizing the stability of the two Higgs doublet model potential into Lean: identifying an error in the literature", arXiv:2603.08139 | Formalization exposed an error in a 2006 stability theorem | Model of what formalization can honestly deliver | arxiv.org/abs/2603.08139 |
| S. Krippendorf, J. Tooby-Smith, "Physics as Code: From Scans to Theorems with ITP APIs in SU(5) Model Building", arXiv:2603.28406 | Certified classification of charge spectra, motivated by F-theory model building | Closest string-adjacent Lean work; bounded scans turned into theorems | arxiv.org/abs/2603.28406 |
| M. R. Douglas, S. Hoback, A. Mei, R. Nissim, "Formalization of QFT", arXiv:2603.15770 | Free bosonic 4D Euclidean QFT satisfies the Glimm–Jaffe axioms (Lean 4 + Mathlib) | Positioning | arxiv.org/abs/2603.15770 |
| F. K. Popov, L. Rastelli, "Vertex Operator Algebras in Lean", arXiv:2611.06616 | LeanVOA: Moonshine module, Conway–Norton moonshine, Zhu modular invariance, Verlinde formula; declares no axioms of its own | Monster (not Mathieu) moonshine, done properly | arxiv.org/abs/2611.06616 |
| R. Schmoetten, J. E. Palmer, J. D. Fleuriot, "Towards Formalising Schutz' Axioms for Minkowski Spacetime in Isabelle/HOL", arXiv:2108.10868 | Mechanized axiomatic special relativity | Context | arxiv.org/abs/2108.10868 |
| H. Zhang et al., "PhysProver", arXiv:2601.15737 | Prover model tuned on a physics Lean dataset | Tooling | arxiv.org/abs/2601.15737 |

No machine-checked formalization of the Einstein equations, of supersymmetry, or of 2D
CFT beyond the vertex-algebra work above was found (one search each; absence not
established exhaustively).

## 2. What Mathlib and neighbouring projects provide

| Reference | What it provides | Relevance here | Verified at |
|---|---|---|---|
| `Mathlib.Algebra.Lie.SerreConstruction` | Lie algebras from a Cartan matrix; defines `e₆`, `e₇`, `e₈`, `f₄`, `g₂` (definitions; no dimension theorem on that page) | E8 in heterotic strings, K3 lattice | mathlib4_docs, module page |
| `Mathlib.LinearAlgebra.RootSystem.Defs` | `RootPairing`, `RootDatum`, `IsRootSystem` | Lattices, gauge enhancement | mathlib4_docs |
| `Mathlib.NumberTheory.ModularForms.EisensteinSeries.Defs` | Eisenstein series of level Γ(N), weight k | Elliptic genus | mathlib4_docs |
| `Mathlib.LinearAlgebra.CliffordAlgebra.Basic` | Clifford algebra of a quadratic form | Spinors of `T ⊕ T*` | mathlib4_docs |
| `Mathlib.Analysis.Calculus.DifferentialForm.Basic` | Exterior derivative and `d² = 0` on normed spaces; forms on manifolds listed as TODO | H-flux, Courant bracket | mathlib4_docs |
| `Mathlib.Algebra.Module.ZLattice.Basic` | ℤ-lattices, fundamental domains, covolume | Narain / K3 lattices | mathlib4_docs |
| `Mathlib.Algebra.Vertex.HVertexOperator` | Heterogeneous vertex operators (not full VOAs) | Moonshine | mathlib4_docs |
| Mathlib overview | Lists manifolds, bundles, Riemannian manifolds, Lie groups; does not list K3, Calabi–Yau, Chern classes, de Rham cohomology, sporadic groups, Golay or Leech | States the gap | mathlib.org/mathlib-overview.html |
| S. Hariharan et al., "Progress in Formalizing Sphere Packing in Dimension 8", arXiv:2604.23468 | Dimension-8 optimality formally verified (Feb. 2026) | E8 lattice, modular forms | arxiv.org/abs/2604.23468 |
| Lean community blog, "The Sphere Packing Project, Post 1" (2026-03-02) | Reports a sorry-free dimension-24 proof as well | Leech lattice context | leanprover-community.github.io/blog |
| G. Höhn, "A constructive ATLAS of finite simple groups in Lean", arXiv:2609.35847 | Lean constructions, with order and simplicity, of 15 sporadic groups including `M₂₄` | The object `MathieuRigidity` lacks | arxiv.org/abs/2609.35847 |

## 3. Primary sources for the modules

| Module | Source | Verified at |
|---|---|---|
| T-duality | T. H. Buscher, Phys. Lett. B 194 (1987) 59; Phys. Lett. B 201 (1988) 466 | Crossref, DOIs 10.1016/0370-2693(87)90769-6 and 10.1016/0370-2693(88)90602-8 |
| Double field theory | C. Hull, B. Zwiebach, JHEP 0909:099, arXiv:0904.4664; O. Hohm, C. Hull, B. Zwiebach, JHEP 1008:008, arXiv:1006.4823 | arXiv |
| Generalized geometry | N. Hitchin, arXiv:math/0209099; M. Gualtieri, arXiv:math/0401221 | arXiv |
| Courant bracket | T. J. Courant, "Dirac manifolds", Trans. AMS 319 (1990) 631 (bibliographic data only) | Crossref |
| SYZ | A. Strominger, S.-T. Yau, E. Zaslow, arXiv:hep-th/9606040 | arXiv |
| K3 and dualities | P. S. Aspinwall, arXiv:hep-th/9611137; E. Witten, arXiv:hep-th/9503124 | arXiv |
| Mathieu moonshine | T. Eguchi, H. Ooguri, Y. Tachikawa, arXiv:1004.0956 (observation); T. Gannon, arXiv:1211.5531 (proof that the twisted functions are `M₂₄` characters) | arXiv |
| Swampland | C. Vafa, arXiv:hep-th/0509212; H. Ooguri, C. Vafa, arXiv:hep-th/0605264; G. Obied et al., arXiv:1806.08362 | arXiv |
| Tadpoles | S. Sethi, C. Vafa, E. Witten, arXiv:hep-th/9606122; I. Bena et al., arXiv:2010.10519 | arXiv |
| Tachyon condensation | A. Sen, arXiv:hep-th/9805170; arXiv:hep-th/9911116 | arXiv |
| Vacuum decay, dS | S. Coleman, F. De Luccia, Phys. Rev. D 21 (1980) 3305; S. Kachru et al., arXiv:hep-th/0301240 | APS; arXiv |

## 4. Proof assistants and AI in string / theoretical physics

| Reference | What it establishes | Relevance |
|---|---|---|
| G. B. De Luca, E. Silverstein, G. Torroba, "A Frontier de Sitter model in M theory", arXiv:2612.30255 (v1, 18 Dec 2026) | Explicit M-theory dS model "developed with an AI model"; metastable minimum claimed conditional on EFT power-counting assumptions; ships Python code and "Lean verification of wall vector bundle properties" | Direct precedent for scoped Lean claims in a string paper |
| `gbdl/ds-frontier` (MIT) | Lean in `appendix-f`, Lean 4.35.0 with pinned Mathlib; prints axiom reports; states that EFT bounds are inputs, not proved | Template adopted in `docs/CLAIMS_AUDIT.md` |
| A. Guevara et al., arXiv:2602.12176; M. P. Brenner et al., arXiv:2603.04735 | Recent AI-assisted theoretical-physics results; no proof assistant involved on the abstract pages | Context only |

The De Luca–Silverstein–Torroba paper is the only string/M-theory paper found that ships
Lean proofs, and those cover bundle, trace and arithmetic sub-statements only.

## 5. Gaps and positioning

- Not formalized anywhere that was found: Buscher rules, `O(D,D)` / double field theory,
  Courant algebroids, generalized complex geometry, K3 and Calabi–Yau manifolds,
  `χ(K3) = 24` as a theorem about a surface, SYZ, swampland conjectures, tachyon
  condensation, Coleman–De Luccia, Mathieu moonshine.
- Mathlib lacks the prerequisites for the geometric ones (forms on manifolds, de Rham
  cohomology, Chern classes).
- Consequence for this repository: finite algebraic and combinatorial statements are in
  reach and worth doing well; geometric and conjectural statements are not, and the
  documentation must say so.

## 6. Unverified — not to be cited from here

Seen only in search snippets or behind pages that refused the fetch: a Utrecht BSc thesis
on `M₂₄` in Lean (E. van de Meent, 2024); a Utrecht thesis on the Conway groups in Lean;
the claim that Höhn's ATLAS builds `M₂₄` from the Golay code specifically; Stannett &
Németi (J. Autom. Reasoning 2014) on relativity in Isabelle/HOL; arXiv:2609.09181 and
arXiv:2608.20793; the status of de Rham cohomology upstreaming to Mathlib; the journal
reference of Gannon's paper; whether the dimension-8 sphere-packing repository is
entirely sorry-free today; the full list of Physlib contents beyond directory names.
