# A counterexample to the 6/7-conjecture for the L-domination game

**Author:** Alexander J. D. Russell ([ORCID 0009-0005-1759-4460](https://orcid.org/0009-0005-1759-4460))  
**Date:** 30 December 2026  
**GitHub Release:** [v1.0.0](https://github.com/AlexxRussell/l-domination-game-six-sevenths/releases/tag/v1.0.0)  
**Zenodo DOI:** [`10.5281/zenodo.25808350`](https://doi.org/10.5281/zenodo.25808350)

## Summary

Self-contained refutation of Conjecture 6.7 of Bresar et al. (Aequationes Math. 93 (2019), 1085-1109; arXiv:1807.02695) with an exact formula gamma_Lg(X(H)|A) = floor(19k/2) and gamma'_Lg(X(H)|A) = ceil(19k/2) for all finite simple graphs H on k >= 1 vertices and all premarked roots A subseteq V(H), yielding a 22-vertex connected tree with gamma_Lg = 19 > 132/7 and infinite connected-tree families with unbounded excess m/7, formally verified in Lean 4.37.1.

## Repository Layout

- `paper/l-domination-game-six-sevenths.tex`, `paper/fig_t31_xk2.pdf`, and `paper/l-domination-game-six-sevenths.pdf`: archival manuscript and vector figure (30 December 2026).
- `l-domination-game-six-sevenths_supplement.zip`: compact supplement bundling the Lean sources, verifier, manuscript source, figure, and metadata.
- `CITATION.cff`, `ZENODO_METADATA.json`, `SHA256SUMS`, `LICENSE`: citation metadata and digests.
- `lean/`: pure-`Init` Lean 4.37.1 (`module`-mode) formalization (`4,256` lines across `LDomGame/Defs.lean`, `LDomGame/BlockX.lean`, and `AuditLDomGame.lean`), with `build.sh`, `crosscheck.sh`, `axioms.txt`, and `receipt.json`.
- `verify/`: standalone clean-room Python verifier (`check.py`, dual-mode `-B` / `-B -O`, zero bare `assert`s) and reproducible digest (`report.txt`).

## Acknowledgements and Use of Automated Tools

Automated reasoning tools and large language models were used to assist with proof search, computational verification, manuscript preparation, and formalization. All mathematical definitions, arguments, and statements remain the sole responsibility of the author. Every theorem reported as formally verified was independently checked by the unmodified stock Lean 4.37.1 kernel, `leanchecker` (`--fresh`), and `nanoda_bin` (`3,864` declarations, no errors) using only the standard axioms `propext`, `Classical.choice`, and `Quot.sound`.

## Licensing

The manuscript and explanatory prose are licensed under CC-BY-4.0. Original verification code and companion data are licensed under the MIT License (see `LICENSE`).
