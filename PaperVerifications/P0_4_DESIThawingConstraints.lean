/-!
# P0-4 (`arXiv:2503.14738` & `2503.14743`): DESI DR2 CPL Phantom Crossing vs Canonical Thawing Quintessence

**Papers:**
- DESI Collaboration (M. Abdul Karim et al.), *DESI DR2 Results II: Measurements of Baryon
  Acoustic Oscillations and Cosmological Constraints*, `arXiv:2503.14738` (Mar 2025).
- DESI Collaboration (K. Lodha et al.), *Extended Dark Energy analysis using DESI DR2 BAO
  measurements*, `arXiv:2503.14743` (Mar 2025).
**Pure-Rust Empirical Companion:** `SocrateAI-Scientific-Cosmology-DeSitterWindow` (PR #11,
merged) and `rusty-SUNDIALS` (`crates/dsw-cosmology-ode`, `crates/dsw-g4-likelihood`, PRs #102–#104).

## Scope (Mathlib-Free Lean 4.33.1 Core)
Universally quantified exact rational theorems on the Chevallier–Polarski–Linder (CPL)
equation of state `w(a) = w₀ + w_a (1 - a)`:
1. Any canonical thawing-quintessence trajectory (`-1 < w₀ ≤ 1`, `w_a ≤ 0`, `-1 ≤ w₀ + w_a`)
   satisfies `w(a) ≥ -1` everywhere on `a ∈ [0, 1]`.
2. Any phantom-crossing parameterization (`-1 < w₀` and `w₀ + w_a < -1`) is strictly disjoint
   from canonical thawing and admits a unique exact rational crossing scale factor
   `a_cross = (w₀ + w_a + 1) / w_a ∈ (0, 1)` where `w(a_cross) = -1`.
3. Application to the DESI DR2 + CMB central point `(w₀, w_a) = (-0.752, -0.860)` gives
   exact crossing scale `a_cross = 153 / 215` (`z_cross = 62 / 153`).
4. Mutually exclusive partition of the preregistered Gate G4 2-dof `Δχ²` decision rules
   (`6.18` at `2σ`, `11.83` at `3σ`), resolving the G0 `A2/A3` overlap audit finding.

## Caveats (Rule 6)
This module formalizes exact algebraic properties of the CPL equation of state and decision
gate partitions. Full likelihood integration against DESI DR2 BAO, Pantheon+, Union3, DES-Y5,
and Planck PR4 compressed CMB priors is executed in pure Rust (`rusty-SUNDIALS`) and
independently verified against Cobaya/CAMB (`max |Δχ²| = 0.00237`).
-/

namespace SocrateAI.PaperVerifications.P0_4

/-- Chevallier–Polarski–Linder (CPL) dark-energy equation of state `w(a) = w₀ + w_a (1 - a)`. -/
def wCPL (w0 wa a : Rat) : Rat :=
  w0 + wa * (1 - a)

/-- Canonical thawing-quintessence region in `(w₀, w_a)` space:
    non-phantom today (`-1 < w₀ ≤ 1`), decreasing with time (`w_a ≤ 0`), and non-phantom at
    early times (`-1 ≤ w₀ + w_a`). -/
def IsCanonicalThawing (w0 wa : Rat) : Prop :=
  -1 < w0 ∧ w0 ≤ 1 ∧ wa ≤ 0 ∧ -1 ≤ w0 + wa

/-- Early-time phantom crossing condition: `w(a → 0⁺) = w₀ + w_a < -1`. -/
def CrossesPhantom (w0 wa : Rat) : Prop :=
  w0 + wa < -1

/-- Gate G4 mutually exclusive priority verdict on `Δχ²` (2 dof) vs `ΛCDM` and `M1`. -/
inductive GateG4Verdict
  | supported
  | inconclusive
  | refuted
  deriving Repr, DecidableEq

/-- Priority-ordered Gate G4 classifier resolving the G0 `A2`/`A3` overlap:
    `refuted` takes priority whenever `dchi2_vs_best > 1183/100` (`> 3σ`, 2 dof);
    otherwise `supported` if `dchi2_vs_best ≤ 618/100` (`≤ 2σ`, 2 dof) and `dchi2_vs_lcdm > 618/100`;
    otherwise `inconclusive`. -/
def classifyGateG4 (dchi2_vs_best dchi2_vs_lcdm : Rat) : GateG4Verdict :=
  if 1183 / 100 < dchi2_vs_best then
    GateG4Verdict.refuted
  else if dchi2_vs_best ≤ 618 / 100 ∧ 618 / 100 < dchi2_vs_lcdm then
    GateG4Verdict.supported
  else
    GateG4Verdict.inconclusive

/-- At the present epoch (`a = 1`), `wCPL w0 wa 1 = w0`. -/
theorem wCPL_today (w0 wa : Rat) : wCPL w0 wa 1 = w0 := by
  unfold wCPL
  grind

/-- In the early-universe limit (`a = 0`), `wCPL w0 wa 0 = w0 + wa`. -/
theorem wCPL_early (w0 wa : Rat) : wCPL w0 wa 0 = w0 + wa := by
  unfold wCPL
  grind

/-- Canonical thawing quintessence NEVER crosses the phantom divide `w = -1` for any
    scale factor `a ∈ [0, 1]`. -/
theorem canonical_thawing_never_phantom {w0 wa a : Rat}
    (ht : IsCanonicalThawing w0 wa) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    -1 ≤ wCPL w0 wa a := by
  have _ := ha1
  rcases ht with ⟨_, _, hwa, hsum⟩
  unfold wCPL
  have hneg : 0 ≤ -wa := by grind
  have hprod : 0 ≤ (-wa) * a := Rat.mul_nonneg hneg ha0
  grind

/-- Phantom crossing is strictly disjoint from canonical thawing quintessence. -/
theorem phantom_disjoint_from_thawing (w0 wa : Rat) :
    CrossesPhantom w0 wa → ¬ IsCanonicalThawing w0 wa := by
  intro hph ht
  unfold CrossesPhantom at hph
  rcases ht with ⟨_, _, _, hsum⟩
  grind

/-- Exact phantom-crossing theorem: whenever `-1 < w₀` today and `w₀ + w_a < -1` at early times,
    there exists a UNIQUE exact rational scale factor `a_cross ∈ (0, 1)` where `wCPL = -1`,
    explicitly `a_cross = (w₀ + w_a + 1) / w_a`. -/
theorem cpl_phantom_crossing_unique {w0 wa : Rat}
    (htoday : -1 < w0) (hph : CrossesPhantom w0 wa) :
    let a_cross := (w0 + wa + 1) / wa
    0 < a_cross ∧ a_cross < 1 ∧ wCPL w0 wa a_cross = -1
      ∧ ∀ a : Rat, wCPL w0 wa a = -1 → a = a_cross := by
  unfold CrossesPhantom at hph
  have hpos_neg_wa : 0 < -wa := by grind
  have hinv_pos : 0 < (-wa)⁻¹ := Rat.inv_pos.mpr hpos_neg_wa
  have hnum_neg : 0 < -(w0 + wa + 1) := by grind
  have h0 : 0 < (w0 + wa + 1) / wa := by
    have heq : (w0 + wa + 1) / wa = (-(w0 + wa + 1)) * (-wa)⁻¹ := by grind
    rw [heq]
    exact Rat.mul_pos hnum_neg hinv_pos
  have h1 : (w0 + wa + 1) / wa < 1 := by
    have hdiff : 1 - (w0 + wa + 1) / wa = (w0 + 1) * (-wa)⁻¹ := by grind
    have hgt : 0 < (w0 + 1) * (-wa)⁻¹ := Rat.mul_pos (by grind) hinv_pos
    grind
  refine ⟨h0, h1, ?_, ?_⟩
  · unfold wCPL
    grind
  · intro a ha
    unfold wCPL at ha
    grind

/-- DESI DR2 BAO + CMB central CPL point `(-752/1000, -860/1000)`:
    crosses the phantom divide (`w₀ + w_a = -1612/1000 < -1`) at exact scale factor
    `a_cross = 153 / 215` (redshift `z_cross = 62 / 153`). -/
theorem desi_dr2_cmb_phantom_crossing :
    CrossesPhantom (-752 / 1000) (-860 / 1000)
    ∧ wCPL (-752 / 1000) (-860 / 1000) (153 / 215) = -1 := by
  unfold CrossesPhantom wCPL
  grind

/-- Soundness of the priority-ordered Gate G4 classifier: a model cannot simultaneously be
    classified as `refuted` and `supported`, and `dchi2_vs_best > 1183/100` always forces `refuted`. -/
theorem gateG4_refuted_takes_priority (db dl : Rat) (h : 1183 / 100 < db) :
    classifyGateG4 db dl = GateG4Verdict.refuted
    ∧ classifyGateG4 db dl ≠ GateG4Verdict.supported := by
  unfold classifyGateG4
  rw [if_pos h]
  exact ⟨rfl, by decide⟩

/-! ### Compiled Negative & Sharpness Controls -/

/-- Negative control N1: flat `ΛCDM` (`w₀ = -1, w_a = 0`) does NOT cross the phantom divide. -/
theorem ctl_lcdm_not_phantom : ¬ CrossesPhantom (-1) 0 := by
  unfold CrossesPhantom
  grind

/-- Non-vacuity control N2: `w₀ = -9/10, w_a = -1/10` is a valid canonical thawing point. -/
theorem ctl_thawing_nonvacuous : IsCanonicalThawing (-9 / 10) (-1 / 10) := by
  unfold IsCanonicalThawing
  grind

end SocrateAI.PaperVerifications.P0_4
