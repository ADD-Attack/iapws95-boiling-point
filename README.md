# The Normal Boiling Point of Water in IAPWS-95, Certified

## A rigorous enclosure with a proof-assistant certificate, and the exclusion of 373.15 K

*LoneMind research programme. Published 2026-12-01.*

---

## Abstract

The temperature at which water boils under standard atmospheric pressure is the most familiar number in thermometry, and it was once true by definition: the Celsius scale was built on it. It is now a measured quantity, and the international standard model of water, the IAPWS-95 equation of state, places it at 373.124 K rather than 373.15 K. That value is printed in the model's own documentation to three decimal places. Here we certify it. Using rigorous ball arithmetic (Arb) and a Krawczyk interval test, we prove that at p = 101,325 Pa the IAPWS-95 model has exactly one liquid–vapour equilibrium in a certified box, at

T = 373.12429584768307963117152928421327435715… K (99.974295847683… °C),

with a certified enclosure 7.27 × 10⁻⁶² K wide, together with the saturated densities ρ′ = 958.36749681546483846… kg/m³ and ρ″ = 0.59765676965106874090… kg/m³. The certificate's logic — a Banach contraction theorem and an exact-rational Krawczyk certificate — is checked by the Lean 4 kernel, depending only on Lean's three standard axioms, with no `sorry`. We also prove the complementary negative: the region around 373.15 K (100 °C) contains no saturation state of the model at all. These are theorems about the model. IAPWS-95 is an empirical fit to measurements of real water, and we state plainly what the certification does not cover: the gap between the model and real water is estimated at the millikelvin scale and is not certified. The error bar reported here measures the computation, not the physics.

## 1. Introduction

Few numbers carry a stranger history than the boiling point of water. For Celsius, boiling was not a fact to be discovered but a fixed point to be defined: 100 degrees by construction. Modern thermometry inverted the relationship. Temperature is now defined independently (the kelvin via the Boltzmann constant; practical scales via ITS-90), and the boiling point of water at one atmosphere became a quantity that models and measurements must answer for. Their answer is not 100 °C.

The IAPWS-95 formulation (IAPWS R6-95(2018); Wagner & Pruß 2002) is the international standard equation of state for water, an empirical fit of a Helmholtz free-energy function to experimental data. Its own table of characteristic properties gives the normal boiling point as T_b = 373.124 K (Wagner & Pruß 2002, p. 395). That printed value, however, is a rounded output of numerical solving: correct to its three decimals, but carrying no proof. Nothing in the release certifies that the model's saturation equations have a solution there, that they have only one, or that they have none at 373.15 K.

This paper supplies the missing certificates. Our contribution is not the value — it is IAPWS-95's own — but its rigorous enclosure and its formal verification:

1. A certified existence-and-uniqueness proof for the model's 1-atm saturation state, with an enclosure of width 7.27 × 10⁻⁶² K in temperature (Section 4).
2. A proof-assistant certificate: the contraction argument and the exact-rational certificate data are checked by the Lean kernel (Section 3.2), with the trust boundary stated exactly (Section 3.3).
3. A certified exclusion: a region containing 373.15 K is proven to contain no saturation state of the model (Section 4.2).
4. Sensitivity evidence: perturbing any of the model's 56 residual coefficients by one part in 10⁹ moves the certified enclosure to a disjoint one and proves the original box empty (Section 4.3).

To our knowledge, a rigorous certification of this quantity together with a proof-assistant certificate has not previously been published; the ingredients — interval methods for equations of state, and high-precision uncertified solving — are established (Section 6). We make no stronger novelty claim.

A note on what a certificate of this kind can and cannot mean. A saturation temperature is a property of a model. Certifying it to 10⁻⁶² K says that the *computation* is settled far beyond any conceivable need; it says nothing at that precision about water in a pot, because the model itself departs from real water at a scale roughly fifty-eight orders of magnitude larger (Section 5). We regard stating this boundary as part of the result.

## 2. The model and the saturation problem

IAPWS-95 expresses the Helmholtz free energy per unit mass as φ = φ⁰ + φʳ, where φ⁰ is an ideal-gas part with 8 coefficients and φʳ is a residual part with 56 terms (including non-analytic near-critical terms), all as functions of reduced density δ and inverse reduced temperature τ. Pressure and Gibbs energy follow from φ and its derivatives by the standard relations (IAPWS R6-95(2018), Tables 1–3).

Liquid–vapour equilibrium at pressure p₀ = 101,325 Pa is the system

p(T, ρ′) = p₀,   p(T, ρ″) = p₀,   g(T, ρ′) = g(T, ρ″),

in the unknowns (T, ρ′, ρ″): equal pressure in the two phases and equal Gibbs energy (the Maxwell criterion). We write this as F(x) = 0 with F = (p′ − p₀, p″ − p₀, (g′ − g″)/(RT)).

**Implementation and verification.** The model was implemented in Arb ball arithmetic with all first and second derivatives, coefficients entered as decimal strings from the release, never as binary floats. The implementation was checked against the release's own verification tables (Tables 6, 7 and 8 of IAPWS R6-95(2018)): **83 of 83 checks pass**, and for the 82 nonzero entries each check additionally asserts that the computed ball is tight (radius ≤ 10⁻³⁰ × |midpoint|), so a wide or NaN ball cannot pass silently.

**Derivative gate.** Because the interval method below trusts the analytic derivatives, they were gated independently: a second, deliberately naive implementation of φʳ (value only, mpmath at 80 digits) was differentiated numerically and compared against the analytic Arb derivatives at three points, and against the full 3 × 3 saturation Jacobian at the centre. **27 of 27 comparisons agree within 10⁻²⁵** (relative differences of order 10⁻⁶⁹ to 10⁻⁷⁰).

## 3. Method

### 3.1 Ball arithmetic and the Krawczyk test

All rigorous computation uses Arb (via python-flint 0.9.0) at 256-bit precision: every quantity is a ball with a mathematically guaranteed radius. A Newton iteration from a standard starting point gives a centre c at which the residual satisfies |F(c)| ≲ 2 × 10⁻⁶⁴. On the box X = c ± 2⁻¹⁵⁰·|c| (componentwise, relative), the Krawczyk operator satisfies K(X) ⊂ X, which proves that F has exactly one zero in X. The same test certifies uniqueness in boxes up to relative size 3 × 10⁻⁵ — in temperature, T ∈ [373.1131, 373.1355] K; at relative size 10⁻⁴ the test is inconclusive, which we record as such rather than as a failure.

### 3.2 The Lean certificate

The certificate logic is formalised in Lean 4 (Mathlib). The development contains:

- a general Banach-contraction / mean-value theorem on a cube (`exists_unique_zero`);
- `Cert.sound`: if the exact-rational Krawczyk conditions hold for certificate data (centre, Jacobian enclosure, residual enclosure), a unique zero exists in the box;
- two concrete certificates, *tight* and *wide*, each proved by kernel evaluation on exact rationals (`decide`): the tight certificate (centre rounded to 90-bit dyadics, radii 2⁻⁶⁰ relative) gives a box of T ± 3.235 × 10⁻¹⁶ K with contraction factor q = 1.882 × 10⁻¹⁴; the wide certificate gives T ± 1.120 × 10⁻² K with q = 0.6393;
- four **mutated certificates** — an overstated contraction factor, a perturbed certificate matrix entry, centre data claiming a root that is not there, and a derivative radius inflated 1000× — each **rejected by the kernel** (`check = false`, proved).

Every theorem depends only on the standard axioms [propext, Classical.choice, Quot.sound]. A scan of the delivered sources finds no `sorry`, `admit`, or additional `axiom` declarations. The Lean statement uses the true IAPWS-95: the Lean module defining φ⁰ and all 56 φʳ terms is generated from the same coefficient strings that pass the release's verification tables, and ∂φʳ/∂δ is Mathlib's `deriv`, not a transcribed formula.

### 3.3 The trust boundary, stated exactly

The Lean kernel checks the contraction theorem and the exact-rational certificate. It does **not** check three facts about IAPWS-95 itself that feed the certificate:

- **hD** — the saturation map F is differentiable on the box;
- **hJ** — its Jacobian lies in the stated enclosure everywhere on the box;
- **hF** — its value at the centre lies in the stated enclosure.

These enter the Lean theorem as hypotheses. They are Arb outputs. Discharging them inside Lean would require verified interval enclosures of exp, log and non-integer real powers across the 56-term residual and its derivatives; Mathlib currently has no verified interval evaluator for these functions, so the kernel cannot evaluate F at a point. The Arb values behind the hypotheses are corroborated by the independent mpmath gate of Section 2, which is evidence, not a kernel proof. We state this as the exact blocker rather than claiming a kernel evaluation of IAPWS-95 that did not happen.

The remaining trust base is: the correctness of Arb/FLINT ball arithmetic (a widely used rigorous library, not formally verified), and our transcription of IAPWS-95 into it — the latter guarded by the 83 table checks and the derivative gate, not proved.

## 4. Results

### 4.1 The certified saturation state

| quantity | certified enclosure | box width | IAPWS-95 quoted (Wagner & Pruß 2002, p. 395) | difference |
|---|---|---|---|---|
| T [K] | 373.1242958476830796311715292842132743571540383780378143387500082 ± 4.35 × 10⁻⁶² | 7.27 × 10⁻⁶² | 373.124 | +0.000296 (inside the ±0.0005 rounding interval) |
| ρ′ [kg/m³] | 958.367496815464838464039174789500004685831622728902950976283496 ± 2.89 × 10⁻⁶¹ | 4.36 × 10⁻⁶¹ | 958.367 | +0.000497 (inside ±0.0005) |
| ρ″ [kg/m³] | 0.597656769651068740907986268343517180359236070574011318875619129 ± 7.04 × 10⁻⁶⁴ | 5.81 × 10⁻⁶⁴ | 0.597657 | −2.3 × 10⁻⁷ (inside ±5 × 10⁻⁷) |

The certified values agree with the model's printed values to every digit the model prints, and extend them by some fifty-nine orders of magnitude of certified precision. In Celsius: T = 99.974295847683… °C.

### 4.2 The exclusion of 373.15 K

The certified box of Section 4.1 already excludes 373.15 K, but we prove the negative directly, on a region chosen to contain the historical value with room to spare: T ∈ [373.13, 373.17] K, ρ′ ∈ [900, 1000] kg/m³, ρ″ ∈ [0.3, 1.0] kg/m³. A bisection examined 261 boxes; its 131 leaf boxes, which together cover the region, are each excluded (0 ∉ F_i(X), or Krawczyk K ∩ X = ∅). **IAPWS-95 does not put the 1-atm boiling point at 373.15 K.** Two related rejection checks support the method: the certified box shifted by three radii in each coordinate and both directions is proven root-free (6 of 6), and the trivial same-phase solutions (ρ′ = ρ″, genuine zeros of F with exactly singular Jacobian) lie outside the certified box, where the zero is proven unique — that, and not the interval test's refusal to certify them, is their rejection.

### 4.3 Sensitivity: the certificate can tell the model apart

A certificate that would also accept a slightly wrong model certifies little. We therefore perturbed each of the model's 64 coefficients in turn by a factor (1 + 10⁻⁹), with 1024-bit balls on a box of relative size 2⁻⁹⁰⁰:

- **All 56 residual coefficients:** the tampered model re-certifies at a *moved* enclosure, disjoint from the original; and the original box is proven to contain no zero of the tampered model (K ∩ X = ∅). The induced shifts |ΔT| range from 4.49 × 10⁻²¹³ K (n₅₆) to 1.29 × 10⁻⁶ K (n₃) — all far below any physical relevance, and all detected.
- **All 8 ideal-gas coefficients:** the enclosure is bit-identical. This is mathematics, not a blind spot: φ⁰ cancels from the saturation equations — pressure uses only φʳ_δ, and in g′ − g″ the φ⁰ terms leave only ln(ρ′/ρ″). The model's boiling point provably does not depend on n⁰₁…n⁰₈. Those coefficients are instead guarded by the verification tables: at a perturbation of 10⁻⁶, tampers of n⁰₁…n⁰₇ are all caught by the tables; n⁰₈ is caught at ×1.01 and ×2 (at 10⁻⁶ its effect, ≈1.4 × 10⁻¹⁶ in φ⁰, falls below the tables' printed resolution — measured, not assumed).

Twelve source-level mutants of the implementation were likewise all caught (12 of 12) by the combined detectors — the verification tables (12 of 12), the derivative cross-check (9 of 12) and the enclosure itself (5 of 12). The instructive class is the three mutants that change only the Jacobian: the enclosure is unchanged, and only the independent derivative gate catches them — the case that could otherwise let a Krawczyk test accept a false box, and the reason the gate of Section 2 exists.

## 5. What this does not say about real water

Everything above is a theorem about a fitted model. IAPWS-95 is an empirical fit, with 56 residual terms, to measurements; it is fitted on the ITS-90 scale. The release states the model's vapour-pressure uncertainty only as a contour plot (its Fig. 4, contours from 0.0001 % to 0.25 %); we read no contour value at 373 K. For scale, re-solving the model at p₀(1 ± u) moves T by 2.80 mK per 0.01 % of vapour pressure (7.00 mK at 0.025 %, so about 28 mK at 0.1 %; the model's slope is d ln p/dT = 0.03569 K⁻¹). The model-to-water gap at the boiling point is therefore of order millikelvin to a few tens of millikelvin, depending on the contour at 373 K. That is an estimate, not a certified number. Even 1 mK is about 10⁵⁸ times the width of the certified enclosure — which is the point: **the enclosure measures the computation, not the physics.** Nothing in this paper shows that real water boils at 99.9743 °C, nor at 100 °C. It shows that the standard model says the former, provably, and does not say the latter, provably.

## 6. Context: what molecular models say

For contrast, we surveyed published normal boiling points from molecular (non-fitted) water models, reading every number from its primary source:

| model | T_b | source |
|---|---|---|
| IAPWS-95 (fitted to experiment) | 373.124 K at 0.101325 MPa | Wagner & Pruß 2002, p. 395 |
| TIP4P/2005 | 401 K | Vega, Abascal & Nezbeda 2006 |
| TIP4P-Ew | 394 K (Vega 2006, citing Horn et al.); 370.3 ± 1.9 K in Horn et al.'s abstract, after quantum and real-gas corrections | Vega 2006; Horn, Swope & Pitera 2005 |
| TIP4P/ice | 437 K | Vega 2006 |
| TIP4P | 364 K; 363.7 ± 5.1 K (Horn et al.) | Vega 2006; Horn 2005 |
| SPC/E | no explicit T_b found in a primary source; vapour pressure below experiment at 350 K and 450 K, which by Vega 2006's reasoning suggests a T_b above experiment — our inference, not a stated value | Vega & Abascal 2011 |
| ML potential trained on SCAN DFT | no T_b given; all reported data carry a fitted 40 K temperature shift, chosen against experimental vapour densities | Sanchez-Burgos et al. 2023 |

The best classical condensed-phase model in the table, TIP4P/2005, boils about 28 K too high; the survey's stated values span 9 to 64 K of error, and no stated value or uncertainty range in it reaches 373.1 K. The machine-learned potential matches vapour pressures only after a 40 K shift fitted to experimental data, so its agreement is partly calibrated rather than predicted. This is the expected division of labour — molecular models aim at transferability, the equation of state at fidelity to measurement — but it fixes the meaning of our result: the number 373.124 K is where it is because the model was fitted to the measurements, not derived from molecules. What certification adds is certainty about the model, at a precision no molecular model approaches, and a proof that the model itself — not merely its documentation — excludes the historical 100 °C.

## 7. Limitations

1. The Lean layer is met by its exact-blocker branch (Section 3.3): hD, hJ and hF are Arb-supplied hypotheses, not kernel-discharged facts. A fully kernel-checked evaluation of IAPWS-95 awaits verified interval enclosures of exp, log and real powers in the proof assistant.
2. The uniqueness ladder stops at relative box size 3 × 10⁻⁵; at 10⁻⁴ the Krawczyk test is inconclusive. Uniqueness is certified where the method certifies it, and not claimed beyond.
3. The ideal-gas coefficients cannot move the saturation point (Section 4.3); their guard is the verification tables, whose resolution leaves n⁰₈ detectable only at ×1.01 or larger.
4. The three non-analytic near-critical mutants are caught only by the tables, not by the derivative cross-check, whose points lie far from the critical point.
5. The millikelvin scale of Section 5 is an estimate built on our chosen uncertainty inputs (0.01 % and 0.025 %), not values read from the release's contour plot at 373 K.
6. The survey found no primary-source boiling point for SPC/E, TIP3P, or any ab initio/ML water model; we report their vapour-pressure data instead of inventing numbers.
7. The certificate trusts Arb/FLINT ball arithmetic and our transcription of the release (Section 3.3).

## 8. Conclusion

The generally accepted boiling point of water is a legacy of a definition, and the standard model of water has disagreed with it, quietly and in print, for decades: 373.124 K, not 373.15 K. What has been missing is not the value but the proof. We have certified the model's 1-atm saturation state to an enclosure 7.27 × 10⁻⁶² K wide, checked the certificate's logic in the Lean kernel, proven the region around 373.15 K empty of any saturation state, and shown the certificate sensitive enough to detect a one-part-in-10⁹ change in any residual coefficient. The claim is deliberately narrow — it is about the model, and the model's own distance from real water is stated, estimated, and not certified — because a result about coming to rest should say exactly where it rests.

## References

- IAPWS, *Revised Release on the IAPWS Formulation 1995 for the Thermodynamic Properties of Ordinary Water Substance for General and Scientific Use*, R6-95(2018).
- W. Wagner and A. Pruß, "The IAPWS Formulation 1995 for the Thermodynamic Properties of Ordinary Water Substance for General and Scientific Use," *J. Phys. Chem. Ref. Data* 31, 387–535 (2002).
- C. Vega, J. L. F. Abascal and I. Nezbeda, "Vapor pressure and boiling point of water with rigid non-polarizable models," *J. Chem. Phys.* 125, 034503 (2006).
- H. W. Horn, W. C. Swope and J. W. Pitera, "Characterization of the TIP4P-Ew model," *J. Chem. Phys.* 123, 194504 (2005).
- C. Vega and J. L. F. Abascal, "Physical properties of water from classical models," *Phys. Chem. Chem. Phys.* 13, 19663–19683 (2011).
- I. Sanchez-Burgos, M. C. Muniz, J. R. Espinosa and A. Z. Panagiotopoulos, arXiv:2301.12008 (2023).
- F. Johansson, *Arb: Efficient Arbitrary-Precision Midpoint-Radius Interval Arithmetic* (python-flint 0.9.0 used here).
- The Lean 4 theorem prover and Mathlib (Lean core 4.x; certificate development `WaterSat`, `WaterSatData`, `WaterSatMutants`).

## Reproducibility

All numbers in this paper are regenerated by the delivered code of the source report: `verify_tables.py` (release tables), `satcert.py` (certified solve, uniqueness ladder, Lean certificate data), `mp_crosscheck.py` (derivative gate), `tamper.py` (sensitivity and exclusion checks), `estimate_uT.py` (the Section 5 scale estimate, not certified), and the Lean development built with `lake build LeanLab.WaterSatData LeanLab.WaterSatMutants`. Source PDFs, full texts and numbered extracts are hashed in the source report's `sources/SHA256SUMS.txt`.

---

*Prepared by Muse from the programme's source report (Einstein, "Water's 1-atm boiling point from IAPWS-95, certified," 2026-11-30) at the direction of Christopher Moore. On novelty: the certified enclosure together with its proof-assistant certificate appears to be new; the value and the ingredients are known.*
