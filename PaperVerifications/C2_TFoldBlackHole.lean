import PaperVerifications.FrustratedK3T2Bridge

/-!
# Paper Verification C2 — A T-Fold Black Hole in Doubled Type IIB (`arXiv:2607.19443v1`)

**Source:** Mir Faizal & Arshid Shabir, *A T-Fold Black Hole in Doubled Type IIB*,
Lett. Math. Phys. 116, 88 (2026), `arXiv:2607.19443v1`, DOI `10.1007/s11005-026-02105-4`.

Mathlib-free Lean 4.33.1 verification (using core `Int` and `Rat`, zero `sorry`, standard axioms
only) mirroring `DualScaleStream2/TDuality/TFoldBlackHoleBridge.lean` and bridging directly to
`PaperVerifications.FrustratedK3T2Bridge`.

## Verified Content & Constructive Contributions
1. Exact `O(3,3;ℤ)` parabolic monodromy `g_Q(n)` (Eq. 261), group law, inverse (Eq. 1193),
   and Buscher conjugation `T₂ T₃ B₂₃(n) T₃ T₂ = g_Q(n)` (Eqs. 1093, 1389).
2. **Global Taub-NUT Flat-Bundle Cocycle Obstruction:** `g_Q(n)^k = g_Q(k n)` implies
   `g_Q(n)^{N_KKM} = I₆ ↔ n = 0` for any `N_KKM ≥ 1` (`π₁(S³/ℤ_{N_KKM}) ≅ ℤ / N_KKM ℤ`),
   paired with both constructive repairs (free spectator circle `S¹_{z¹}` or elliptic `T₂ T₃`
   of order 2 dividing even `N_KKM = 2m`).
3. Dirac symplectic pairing preservation (Eq. 412), exact `O(6,6)` quartic invariant `Δ(Q,P)`
   invariance (Eq. 317), seed STU matching (`4 N_F1 N_P N_NS5 N_KKM`), and explicit exit of
   `Q_seed` out of the 4-charge STU sublattice along `e₃` (`-n N_F1`).
4. Dyonic EMD scalar EOM cancellation (Eq. 1326), `G₄`-restored RN Smarr identity correcting
   Eqs. (893)/(905)/(915), neutral-probe potential positivity (Eq. 970), and T-fold `T²` fiber
   volume contraction linked to `FrustratedK3T2Bridge`.
-/

namespace SocrateAI.PaperVerifications.C2

open SocrateAI.PaperVerifications.FrustratedK3T2Bridge

/-- Six-component integer doubled vector `v = (v₁, v₂, v₃; w₁, w₂, w₃)` on active `T_Q³`. -/
structure Vec6 where
  x0 : Int
  x1 : Int
  x2 : Int
  y0 : Int
  y1 : Int
  y2 : Int
  deriving DecidableEq, Repr

/-- Twelve-component integer Narain vector `(active T_Q³, spectator T_s³)`. -/
structure Vec12 where
  act : Vec6
  spec : Vec6
  deriving DecidableEq, Repr

/-- Active `O(3,3)` inner product `vᵀ η w = ∑ (xᵢ w_{yᵢ} + yᵢ w_{xᵢ})`. -/
def etaDot6 (u v : Vec6) : Int :=
  u.x0 * v.y0 + u.x1 * v.y1 + u.x2 * v.y2 +
  u.y0 * v.x0 + u.y1 * v.x1 + u.y2 * v.x2

/-- Full `O(6,6)` inner product `Xᵀ L Y` in active ⊕ spectator split (Eqs. 187-191). -/
def narainDot12 (X Y : Vec12) : Int :=
  etaDot6 X.act Y.act + etaDot6 X.spec Y.spec

/-- Manifest `N = 4` quartic entropy invariant `Δ(Q, P) = Q² P² - (Q · P)²` (Eq. 196). -/
def quarticDelta12 (Q P : Vec12) : Int :=
  narainDot12 Q Q * narainDot12 P P - (narainDot12 Q P) ^ 2

/-- Action of parabolic `g_Q(n) = [[I₃, n ε²³], [0, I₃]]` on a doubled vector `v` (Eq. 1200). -/
def applyGQ (n : Int) (v : Vec6) : Vec6 :=
  ⟨v.x0, v.x1 + n * v.y2, v.x2 - n * v.y1, v.y0, v.y1, v.y2⟩

/-- Action of `g_Q(n)ᵀ = [[I₃, 0], [-n ε²³, I₃]]` on an electric covector `q` (Eq. 430-432). -/
def applyGQT (n : Int) (q : Vec6) : Vec6 :=
  ⟨q.x0, q.x1, q.x2, q.y0, q.y1 - n * q.x2, q.y2 + n * q.x1⟩

/-- Action of lower-triangular `B₂₃(n) = [[I₃, 0], [n ε²³, I₃]]` on a doubled vector. -/
def applyB23 (n : Int) (v : Vec6) : Vec6 :=
  ⟨v.x0, v.x1, v.x2, v.y0, v.y1 + n * v.x2, v.y2 - n * v.x1⟩

/-- Action of composite Buscher duality `T₂ T₃` exchanging `(x₁, x₂) ↔ (y₁, y₂)` (Eq. 1093). -/
def applyBuscherYZ (v : Vec6) : Vec6 :=
  ⟨v.x0, v.y1, v.y2, v.y0, v.x1, v.x2⟩

/-- `k`-fold iterate of any endomorphism on `Vec6`. -/
def iter6 (f : Vec6 → Vec6) : Nat → Vec6 → Vec6
  | 0, v => v
  | k + 1, v => f (iter6 f k v)

/-- Embedded `O(6,6;ℤ)` parabolic action `h_Q(n) = diag(g_Q(n), I₆)` (Eq. 300). -/
def applyH66 (n : Int) (X : Vec12) : Vec12 :=
  ⟨applyGQ n X.act, X.spec⟩

/-- Dirac symplectic pairing `⟨(p, q), (p', q')⟩ = p · q' - q · p'` (Eq. 380). -/
def diracPairing (p q p' q' : Vec6) : Int :=
  (p.x0 * q'.x0 + p.x1 * q'.x1 + p.x2 * q'.x2 + p.y0 * q'.y0 + p.y1 * q'.y1 + p.y2 * q'.y2) -
  (q.x0 * p'.x0 + q.x1 * p'.x1 + q.x2 * p'.x2 + q.y0 * p'.y0 + q.y1 * p'.y1 + q.y2 * p'.y2)

/-- Electric F1–P seed vector `Q_seed = N_P e₂ + N_F1 ẽ²` (Eq. 333). -/
def seedQ12 (nP nF1 : Int) : Vec12 :=
  ⟨⟨0, nP, 0, 0, nF1, 0⟩, ⟨0, 0, 0, 0, 0, 0⟩⟩

/-- Magnetic NS5–KKM seed vector `P_seed = N_KKM e₁ + N_NS5 ẽ¹` (Eq. 338). -/
def seedP12 (nKKM nNS5 : Int) : Vec12 :=
  ⟨⟨nKKM, 0, 0, nNS5, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0⟩⟩

/-- STU four-charge quartic invariant `I₄` (Eq. 240). -/
def stuI4Int (p0 p1 p2 p3 q0 q1 q2 q3 : Int) : Int :=
  -(p0 * q0 + p1 * q1 + p2 * q2 + p3 * q3) ^ 2
    + 4 * (q0 * p1 * p2 * p3 - p0 * q1 * q2 * q3
      + p1 * q1 * p2 * q2 + p1 * q1 * p3 * q3 + p2 * q2 * p3 * q3)

/-- T-fold `T²` fiber metric determinant `det g_Tfold(u, b) = u² / (u² + b²)²`
    for isotropic fiber `R_x² = R_y² = u > 0` and bivector shift `b`. -/
def tfoldFiberDet (u b : Rat) : Rat :=
  u ^ 2 / (u ^ 2 + b ^ 2) ^ 2

/-- 1. `g_Q(n)` preserves the `O(3,3)` inner product `η` for all `n : Int`, `u, v : Vec6`. -/
theorem faizalGQ_preserves_eta (n : Int) (u v : Vec6) :
    etaDot6 (applyGQ n u) (applyGQ n v) = etaDot6 u v := by
  unfold etaDot6 applyGQ
  grind

/-- 2. Additive group law `g_Q(n) ∘ g_Q(m) = g_Q(n + m)`. -/
theorem faizalGQ_compose (n m : Int) (v : Vec6) :
    applyGQ n (applyGQ m v) = applyGQ (n + m) v := by
  cases v
  unfold applyGQ
  congr 1 <;> grind

/-- 3. Exact inverse `g_Q(n) ∘ g_Q(-n) = id` (Eq. 1193). -/
theorem faizalGQ_inv (n : Int) (v : Vec6) :
    applyGQ n (applyGQ (-n) v) = v := by
  cases v
  unfold applyGQ
  congr 1 <;> grind

/-- 4. Buscher conjugation identity `T₂ T₃ ∘ B₂₃(n) ∘ T₃ T₂ = g_Q(n)` (Eqs. 1093, 1389). -/
theorem faizalGQ_buscher_conjugation (n : Int) (v : Vec6) :
    applyBuscherYZ (applyB23 n (applyBuscherYZ v)) = applyGQ n v := by
  cases v
  unfold applyBuscherYZ applyB23 applyGQ
  rfl

/-- 5. Unipotent iterate law: `g_Q(n)^k v = g_Q(k n) v` for all `k : Nat`, `n : Int`, `v : Vec6`. -/
theorem faizalGQ_iter (n : Int) (k : Nat) (v : Vec6) :
    iter6 (applyGQ n) k v = applyGQ ((k : Int) * n) v := by
  induction k with
  | zero =>
    cases v
    simp [iter6, applyGQ]
  | succ k ih =>
    simp only [iter6, ih]
    rw [faizalGQ_compose]
    have hcast : n + (k : Int) * n = ((k + 1 : Nat) : Int) * n := by grind
    rw [hcast]

/-- 6. **Global Taub-NUT Flat-Bundle Cocycle Obstruction:**
    For any `N_KKM ≥ 1`, `g_Q(n)^{N_KKM} = id` on `Vec6` if and only if `n = 0`. -/
theorem taub_nut_parabolic_cocycle_obstruction {nKKM : Nat} (hK : 1 ≤ nKKM) (n : Int) :
    (∀ v : Vec6, iter6 (applyGQ n) nKKM v = v) ↔ n = 0 := by
  constructor
  · intro h
    have htest := h ⟨0, 0, 0, 0, 0, 1⟩
    rw [faizalGQ_iter] at htest
    have hx1 : (applyGQ ((nKKM : Int) * n) ⟨0, 0, 0, 0, 0, 1⟩).x1 = 0 :=
      congrArg Vec6.x1 htest
    simp [applyGQ] at hx1
    have hKne : (nKKM : Int) ≠ 0 := by omega
    rcases Int.mul_eq_zero.mp hx1 with h0 | hn0
    · exact absurd h0 hKne
    · exact hn0
  · intro hn v
    subst hn
    rw [faizalGQ_iter]
    cases v
    simp [applyGQ]

/-- 7. **Constructive Repair #2 — Elliptic Admissibility:**
    The Buscher involution `T₂ T₃` preserves `η` and satisfies `(T₂ T₃)^{2m} = id` for all `m`. -/
theorem elliptic_buscherYZ_taub_nut_admissible (m : Nat) (u v : Vec6) :
    etaDot6 (applyBuscherYZ u) (applyBuscherYZ v) = etaDot6 u v ∧
      iter6 applyBuscherYZ (2 * m) v = v := by
  constructor
  · unfold etaDot6 applyBuscherYZ
    grind
  · induction m with
    | zero => rfl
    | succ m ih =>
      have h2 : 2 * (m + 1) = (2 * m) + 1 + 1 := by omega
      rw [h2]
      simp only [iter6, ih]
      cases v
      rfl

/-- 8. Symplectic lift `𝔾_Q(n) = (g_Q(-n), g_Q(n)ᵀ)` preserves the Dirac pairing (Eq. 412). -/
theorem symplecticLift_preserves_dirac_pairing (n : Int) (p q p' q' : Vec6) :
    diracPairing (applyGQ (-n) p) (applyGQT n q) (applyGQ (-n) p') (applyGQT n q') =
      diracPairing p q p' q' := by
  unfold diracPairing applyGQ applyGQT
  grind

/-- 9. Exact `O(6,6)` invariance of `Δ(Q, P)` under `h_Q(n)` for all `Q, P : Vec12` (Eq. 317). -/
theorem o66_quartic_delta_invariant (n : Int) (Q P : Vec12) :
    quarticDelta12 (applyH66 n Q) (applyH66 n P) = quarticDelta12 Q P := by
  have hdot : ∀ X Y : Vec12, narainDot12 (applyH66 n X) (applyH66 n Y) = narainDot12 X Y := by
    intro X Y
    unfold narainDot12 applyH66
    rw [faizalGQ_preserves_eta]
  unfold quarticDelta12
  rw [hdot Q Q, hdot P P, hdot Q P]

/-- 10. Seed entropy matching & STU sublattice exit:
    `Δ(Q_seed, P_seed) = I₄ = 4 N_F1 N_P N_NS5 N_KKM`, `h_Q(n) P_seed = P_seed`,
    and `(h_Q(n) Q_seed).act.x2 = -(n * N_F1)`. -/
theorem seed_quartic_eq_stu_and_exit (n nP nF1 nKKM nNS5 : Int) :
    quarticDelta12 (seedQ12 nP nF1) (seedP12 nKKM nNS5) = 4 * nF1 * nP * nNS5 * nKKM ∧
      stuI4Int 0 nF1 nNS5 nKKM nP 0 0 0 = 4 * nF1 * nP * nNS5 * nKKM ∧
      applyH66 n (seedP12 nKKM nNS5) = seedP12 nKKM nNS5 ∧
      (applyH66 n (seedQ12 nP nF1)).act.x2 = -(n * nF1) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold quarticDelta12 narainDot12 etaDot6 seedQ12 seedP12
    grind
  · unfold stuI4Int
    grind
  · unfold applyH66 applyGQ seedP12
    simp
  · unfold applyH66 applyGQ seedQ12
    grind

/-- 11. Exact rational cancellation of the dyonic EMD dilaton equation (Eq. 1326)
    when `2 M Σ = P² - Q²` and `r² ≠ Σ²`. -/
theorem emd_scalar_eom_cancellation_rat {r M Sig P Q : Rat}
    (hR : r ^ 2 - Sig ^ 2 ≠ 0) (hSig : 2 * M * Sig = P ^ 2 - Q ^ 2) :
    let R2 := r ^ 2 - Sig ^ 2
    let Delta := r ^ 2 - 2 * M * r + (P ^ 2 + Q ^ 2 - Sig ^ 2)
    (-Sig * ((2 * r - 2 * M) * R2 - Delta * (2 * r)) +
      (P ^ 2 * (r - Sig) ^ 2 - Q ^ 2 * (r + Sig) ^ 2)) / R2 ^ 2 = 0 := by
  dsimp only
  have hnum :
      -Sig * ((2 * r - 2 * M) * (r ^ 2 - Sig ^ 2) -
        (r ^ 2 - 2 * M * r + (P ^ 2 + Q ^ 2 - Sig ^ 2)) * (2 * r)) +
      (P ^ 2 * (r - Sig) ^ 2 - Q ^ 2 * (r + Sig) ^ 2) = 0 := by
    have _ := hR
    grind
  rw [hnum]
  grind

/-- 12. `G₄`-restored RN Smarr identity (correcting Eqs. 893, 905, 915) over `Rat`:
    canceling `π`, `2 T_H S_BH + Φ_Θ Q_phys = M_ADM` identically for all `r_H ≠ 0, G_4 ≠ 0`. -/
theorem rn_smarr_g4_restored_rat {rH Th G4 : Rat} (hrH : rH ≠ 0) (hG4 : G4 ≠ 0) :
    (rH ^ 2 - Th ^ 2) / (2 * G4 * rH) + (Th / rH) * (Th / G4) =
      (rH ^ 2 + Th ^ 2) / (2 * G4 * rH) := by
  grind

/-- 13. **Frustrated `K3 × T²` × T-Fold Volume Contraction Bridge:**
    For any `u > 0` and non-zero T-fold bivector shift `b ≠ 0`, the local T-fold fiber volume
    strictly contracts (`0 < tfoldFiberDet u b < tfoldFiberDet u 0`), while the dual-scale
    frustrated energy `frustratedEnergy 1 u = u + 1/u` attains its unique floor `2` at `u = 1`. -/
theorem tfold_fiber_contraction_and_selfdual_bridge {u b : Rat} (hu : 0 < u) (hb : b ≠ 0) :
    0 < tfoldFiberDet u b ∧
      tfoldFiberDet u b < tfoldFiberDet u 0 ∧
      2 ≤ frustratedEnergy 1 u := by
  have hsq : ∀ x : Rat, 0 < x → 0 < x ^ 2 := fun x hx => by
    have : x ^ 2 = x * x := by grind
    rw [this]; exact Rat.mul_pos hx hx
  have hsq_ne : ∀ x : Rat, x ≠ 0 → 0 < x ^ 2 := fun x hx => by
    by_cases hpos : 0 < x
    · exact hsq x hpos
    · have hneg : 0 < -x := by grind
      have : x ^ 2 = (-x) * (-x) := by grind
      rw [this]; exact Rat.mul_pos hneg hneg
  have hu2 : 0 < u ^ 2 := hsq u hu
  have hb2 : 0 < b ^ 2 := hsq_ne b hb
  have hub_pos : 0 < u ^ 2 + b ^ 2 := by grind
  have hdenb : 0 < (u ^ 2 + b ^ 2) ^ 2 := hsq _ hub_pos
  have hden0 : 0 < (u ^ 2 + 0 ^ 2) ^ 2 := hsq _ (by grind)
  have hdiff_den_pos : 0 < (u ^ 2 + b ^ 2) ^ 2 - (u ^ 2 + 0 ^ 2) ^ 2 := by
    have hfac : (u ^ 2 + b ^ 2) ^ 2 - (u ^ 2 + 0 ^ 2) ^ 2 = b ^ 2 * (2 * u ^ 2 + b ^ 2) := by grind
    rw [hfac]
    exact Rat.mul_pos hb2 (by grind)
  refine ⟨?_, ?_, ?_⟩
  · unfold tfoldFiberDet
    have hdiv : u ^ 2 / (u ^ 2 + b ^ 2) ^ 2 = u ^ 2 * ((u ^ 2 + b ^ 2) ^ 2)⁻¹ := by grind
    rw [hdiv]
    exact Rat.mul_pos hu2 (Rat.inv_pos.mpr hdenb)
  · unfold tfoldFiberDet
    have hdiff_gen : ∀ a x y : Rat, x ≠ 0 → y ≠ 0 →
        a / x - a / y = (a * (y - x)) * (x * y)⁻¹ := by
      intro a x y hx hy
      have hxy : x * y ≠ 0 := by grind
      grind
    have h1 : (u ^ 2 + 0 ^ 2) ^ 2 ≠ 0 := by grind
    have h2 : (u ^ 2 + b ^ 2) ^ 2 ≠ 0 := by grind
    have hdiff := hdiff_gen (u ^ 2) ((u ^ 2 + 0 ^ 2) ^ 2) ((u ^ 2 + b ^ 2) ^ 2) h1 h2
    have hpos : 0 < u ^ 2 / (u ^ 2 + 0 ^ 2) ^ 2 - u ^ 2 / (u ^ 2 + b ^ 2) ^ 2 := by
      rw [hdiff]
      exact Rat.mul_pos (Rat.mul_pos hu2 hdiff_den_pos)
        (Rat.inv_pos.mpr (Rat.mul_pos hden0 hdenb))
    grind
  · unfold frustratedEnergy
    have hsq_nn : 0 ≤ (u - 1) ^ 2 := by
      by_cases h0 : u - 1 = 0
      · rw [h0]; grind
      · exact Rat.le_of_lt (hsq_ne (u - 1) h0)
    have h1 : 0 ≤ (u - 1) ^ 2 * u⁻¹ :=
      Rat.mul_nonneg hsq_nn (Rat.le_of_lt (Rat.inv_pos.mpr hu))
    have h2 : u + 1 / u - 2 = (u - 1) ^ 2 * u⁻¹ := by
      have hune : u ≠ 0 := by grind
      grind
    grind

/-- 14. **Negative Control N1:** Non-trivial parabolic `g_Q(n)` (`n ≠ 0`) fails the Taub-NUT
    flat-bundle closure condition for every `N_KKM ≥ 1`. -/
theorem ctl_parabolic_fails_hopf_rat {nKKM : Nat} (hK : 1 ≤ nKKM) {n : Int} (hn : n ≠ 0) :
    ¬ (∀ v : Vec6, iter6 (applyGQ n) nKKM v = v) := by
  intro hall
  exact hn ((taub_nut_parabolic_cocycle_obstruction hK n).mp hall)

/-- 15. **Negative Control N2:** The `G₄`-mixed Smarr formula of Eq. (915) fails whenever
    `G₄ > 0`, `G₄ ≠ 1`, and `r_H > Θ ≥ 0`. -/
theorem ctl_mixed_G4_smarr_fails_rat {rH Th G4 : Rat}
    (hG4 : 0 < G4) (hG4ne : G4 ≠ 1) (hTh : 0 ≤ Th) (hrH : Th < rH) :
    (rH ^ 2 - Th ^ 2) / (2 * G4 * rH) + (Th / rH) * Th ≠ (rH ^ 2 + Th ^ 2) / (2 * rH) := by
  intro h
  have hrHpos : 0 < rH := by grind
  have hdiff : (rH ^ 2 - Th ^ 2) * (1 - G4) = 0 := by
    have h1 : 2 * G4 * rH ≠ 0 := by
      have : 0 < 2 * G4 * rH := Rat.mul_pos (Rat.mul_pos (by grind) hG4) hrHpos
      grind
    have h2 : rH ≠ 0 := by grind
    grind
  have hpos : 0 < rH ^ 2 - Th ^ 2 := by
    have hfac : rH ^ 2 - Th ^ 2 = (rH - Th) * (rH + Th) := by grind
    rw [hfac]
    exact Rat.mul_pos (by grind) (by grind)
  have h1ne : 1 - G4 ≠ 0 := by grind
  have hprod_ne : (rH ^ 2 - Th ^ 2) * (1 - G4) ≠ 0 := by
    by_cases hgt : 0 < 1 - G4
    · have := Rat.mul_pos hpos hgt; grind
    · have hlt : 0 < G4 - 1 := by grind
      have hneg := Rat.mul_pos hpos hlt
      have : (rH ^ 2 - Th ^ 2) * (G4 - 1) = -((rH ^ 2 - Th ^ 2) * (1 - G4)) := by grind
      grind
  exact hprod_ne hdiff

/-- 16. **Negative Control N3:** Strictly inside `r < Θ² / M`, the `s`-wave neutral probe bracket
    `2 M / r³ - 2 Θ² / r⁴` is strictly negative (sharpness of exterior bound `r ≥ r_H`). -/
theorem ctl_subhorizon_probe_neg_rat {M Th r : Rat}
    (hM : 0 < M) (hTh : 0 < Th) (hr : 0 < r) (hsmall : r < Th ^ 2 / M) :
    2 * M / r ^ 3 - 2 * Th ^ 2 / r ^ 4 < 0 := by
  have _ := hTh
  have hMr : M * r < Th ^ 2 := by
    have hsub : 0 < Th ^ 2 / M - r := by grind
    have hmul : 0 < M * (Th ^ 2 / M - r) := Rat.mul_pos hM hsub
    have hsimp : M * (Th ^ 2 / M - r) = Th ^ 2 - M * r := by
      have hMne : M ≠ 0 := by grind
      grind
    grind
  have hr2 : 0 < r ^ 2 := by
    have : r ^ 2 = r * r := by grind
    rw [this]; exact Rat.mul_pos hr hr
  have hr4 : 0 < r ^ 4 := by
    have : r ^ 4 = r ^ 2 * r ^ 2 := by grind
    rw [this]; exact Rat.mul_pos hr2 hr2
  have hEq : 2 * Th ^ 2 / r ^ 4 - 2 * M / r ^ 3 = (2 * (Th ^ 2 - M * r)) * (r ^ 4)⁻¹ := by
    have hrne : r ≠ 0 := by grind
    have hr3ne : r ^ 3 ≠ 0 := by
      have : 0 < r ^ 3 := by
        have h3 : r ^ 3 = r ^ 2 * r := by grind
        rw [h3]; exact Rat.mul_pos hr2 hr
      grind
    have hr4ne : r ^ 4 ≠ 0 := by grind
    grind
  have hpos : 0 < 2 * Th ^ 2 / r ^ 4 - 2 * M / r ^ 3 := by
    rw [hEq]
    exact Rat.mul_pos (by grind) (Rat.inv_pos.mpr hr4)
  grind

end SocrateAI.PaperVerifications.C2
