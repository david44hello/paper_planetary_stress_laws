# A Planet's Gravity Field Sets an Exact Floor for the Stress Inside It, Whatever Its Material Law

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v1` (2026-12-30)  
**Permanent record:** https://mathpreprints.org/LFWCG.ZVZKK  
**Preprint (Zenodo, v1):** https://doi.org/10.5281/zenodo.25774421  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25774420

## Abstract

Spacecraft measure the gravity field of a planet from outside, but infinitely many interiors fit the same field, and the material law of rock or ice at depth is not known. We prove exact three-dimensional inequalities for the interior that hold for every material law. The first group concerns static equilibrium linearized around a given layered spherical reference planet, with density anomalies of any form. Every gravity harmonic of degree at least two that differs from the first-order response of a fluid planet to rotation and tides forces a definite amount of deviatoric stress, on solid regions of any shape. On spherical shells the bound for finitely many harmonics is the exact infimum, if the reference density is twice continuously differentiable in each layer and no limit is set on the density anomaly or the topography. Surface topography needs stress in a spherical shell even when it leaves no trace in the gravity field, if no external force acts in the same harmonic, the interfaces of the reference planet are not deflected, and the density anomaly is bounded in $L^s$ for some $s>1$; for $s=1$ this fails. A strength limit bounds how deep the top of the stressed region can lie. The second group needs no linearization. We split the gravitational self-energy of any bounded density exactly and bound it sharply from below by mass, radius and moment of inertia. For a body in static equilibrium that rotates about a principal axis, this bounds the mean pressure from below without an equation of state. We apply the bounds to spacecraft data for eight bodies, with gravity coefficients reduced in magnitude by three standard deviations and fixed reference models. If no deviatoric stress is carried below the outer solid shell, the linearized bounds require a root-mean-square von Mises stress of at least 7.73 MPa in the shell of Mars, 2.83 MPa in Earth, 2.49 MPa in Venus, 1.10 MPa in the Moon, and 4.58 kPa in a 30 km thick ice shell of Enceladus. For the seismic reference model of Earth without its ocean, the pressure bound gives 75.93 GPa; the mean pressure of that model is 76.63 GPa.

## Contents

- `paper/planetary_stress_laws_v1.pdf`: the paper (v1, 39 pages).
- `paper/planetary_stress_laws_v1.tex`: its LaTeX source.
- `paper/fig1_solar_system_stress.pdf, paper/fig2_admittance_burial.pdf, paper/fig3_self_energy_virial.pdf, paper/fig4_gpu_3d_verification.pdf`: the figures.
- `SHA256SUMS`: checksums of the files.

## License

- The paper (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- The Lean 4 files and the documentation of this repository: Copyright (C) Dave Goel 2026–now. All rights reserved.

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](timestamps/v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1/SHA256SUMS.txt`](timestamps/v1/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-30 03:25:06 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #982250** (`2026-12-30 03:44:38 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
