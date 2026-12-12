# Dimension-independent estimates for nonlocal stabilizer entropy at Schmidt rank seven

Heming Xiao · Independent Research · 12 December 2026

[Read the proof](rank7_supplement.pdf) · [LaTeX source](rank7_supplement.tex) · [Lean declaration guide](lean_map.md)

This companion to the [v3.1 article](https://doi.org/10.5281/zenodo.24432657) answers the request in [E27 issue 99](https://github.com/jpbruneton/open_quantum_problems/issues/99) for the intermediate estimates on arbitrary qubit registers. The original article, reproduction bundle and formal statements are unchanged.

The seven-page main argument explains the reduction from two complex Schmidt frames, the cancellation of the two register factors in Section 3 and the accounting for both losses in Section 4. The table on page 7 points to the detailed derivations. Appendix F describes the interface to the previously archived computer-assisted proof. This result concerns rank seven and leaves the unrestricted E27 question open.

## Reproduce the additional checks

Extract the companion ZIP or work in this directory. Use Python 3.10 or newer, with assertions enabled. No extra package, network connection or Lean installation is required for these five commands.

```sh
python -B check_exterior.py checks/signed_witnesses.txt
python -B checks/residual_duals.py
python -B checks/shared_exterior.py
python -B checks/shared_half.py
python -B checks/axis_packing.py
```

The first command checks the 286 primitive witnesses used by the 13,104 vectors of Appendix C. The remaining commands verify 237 normalized vector and sign cases, 111 objectives, 2,160 Bernstein coefficients and 131 normalized objectives. The JSON tables and signed witnesses are included. Optional regeneration of candidate prices is separate from exact verification. Compile the single TeX file three times with pdfLaTeX to rebuild the article.

## Connect to the archived proof

For the full formal proof see the [v5 Lean archive](https://doi.org/10.5281/zenodo.24421820). For the exact reproduction layout used here, put the [v3.1 reproduction ZIP](https://github.com/heming-xiao/rank-seven-stabilizer-entropy/raw/v3.1/reproduction/rank-seven-reproduction-v5.zip) beside this README. Its SHA-256 is `a87ff4760d23e00effb4dcb89cfee30e3ace87c6e2a246dd2a47ca876da6928b`. Then run

```sh
python -B inspect_v5.py
python -B inspect_v5.py Rank7FullLocalUnitaryOrbit 17 39
python -B check_exterior.py rank-seven-reproduction-v5.zip
```

The first two commands check the release hashes and display a theorem excerpt. The third reads the original integer witnesses in the Lean sources. The original Python and C++ checks named in Appendices D and F, including `verify_rank7_small_shared_gain.py`, are in `external/rank-seven-reproduction-v1.zip` inside that reproduction bundle. Extract that inner ZIP before running them. The [declaration guide](lean_map.md) distinguishes these traversals from the internal Lean cover. The supplementary checks above do not rerun the entire cover or rebuild Lean.

## Contributions and verification

Heming Xiao initiated and directed this project. OpenAI Codex agents developed the original argument, wrote the code and formal proof, and prepared this exposition and its additional checks under his direction. A separate Codex agent reproduced the complete Lean build on 22 November 2026. Xiao has not personally verified the entire proof. Independent human review is welcome.
