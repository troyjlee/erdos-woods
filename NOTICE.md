# Source notes and attribution

The Erdős–Woods Lean project is directed by Troy Lee. OpenAI Codex
developed this formalization. The files in this export are distributed
under the Apache License 2.0 (see `LICENSE`). Existing source headers are
retained.

## Mathematical sources

The four-term result follows the argument contributed by **justin** in
[Hexagon 2612.04228v2](https://hexagonmath.org/2612.04228v2), December 19,
2026. That version states the radical bound of exponent $1001/1000$.
This implementation specializes the independent-orders estimates of
[OpenAI's spectral height preprint](https://github.com/openai/math/blob/main/preprints/Absolute-spectral-height-inequalities-on-the-projective-line-December-14-2026/build/main.tex)
and uses a different schedule for the finite certificates.

The formulation comparing prime factor sets follows the
[Formal Conjectures proposal for problem 850](https://github.com/google-deepmind/formal-conjectures/pull/10747).
Mingze Gao's [five-term proof](https://github.com/JonahGao786/erdos-woods-lean/releases/tag/v1.0.0)
provided a reference for the application of spectral estimates to this problem.

## Included Lean sources

* `OAI/` contains 717 files of
  [OpenAI's Lean library](https://github.com/openai/math/tree/d8a83e95f2784780115951f4e26343f0de305676/lean).
  The source of this selection is the [copy in Gao's release](https://github.com/JonahGao786/erdos-woods-lean/tree/52ae783c03156ce69982fb866ed52228b8ebf476/ErdosWoods/OAI).
  The four-term build imports no theorem from his five-term proof.
* `Architect.lean` and `Architect/` come from
  [LeanArchitect](https://github.com/hanwenzhu/LeanArchitect/tree/468e8f58fb4ad6e6ad672a08da6d0d0531e95a97).
* `PrimeNumberTheoremAnd/` comes from
  [PrimeNumberTheoremAnd](https://github.com/AlexKontorovich/PrimeNumberTheoremAnd/tree/c39a751132c88b6e8080b74c74023fd95b3d8be0).
  The only edit to these dependencies is marked in `Wiener.lean`.
  The export leaves out the unused declarations `prelim_decay_2`,
  `AbsolutelyContinuous`, `prelim_decay_3` and `decay_alt`.
  The first and third are unfinished in the pinned original.
  The proof of `WeakPNT_AP` is unchanged.

All paths above are relative to `src/` in the exported project.
The export normalizes text line endings to LF.

## Three-term proof

The height estimate follows **justin**, [Hexagon 2612.05329v1](https://hexagonmath.org/2612.05329v1)
(December 21, 2026). It uses the method of Levent Alpöge, an anonymous
collaborator and Claude. Troy Lee directed the project and OpenAI Codex
developed the Lean formalization.

The [Project 11 sources](three/vendor/project-11/src) are a subset of
the original Lean release, copyright 2026 Levent Alpöge, distributed
with [Andrew V. Sutherland’s readable edition](https://github.com/AndrewVSutherland/alpoge-anon-claude/tree/91ea0fd91b5fa65ae27c3b5a743ea0b3a856fb14/original).
The 2,509 files are byte-for-byte copies from the
original archives at that revision. The upstream [notice](three/vendor/project-11/NOTICE)
and [Apache 2.0 license](three/vendor/project-11/LICENSE) accompany them.

Several files under `three/Three/` adapt proofs from Project 11 to the
three-term parameters. The [preparation script](three/prepare.py)
also applies [thirty-eight module edits](three/profile_sources.py) to a
separate build tree after checking the original hashes. The changes
and the proof of the numerical conditions are described in the
[three-term guide](three/README.md). The separate [Benelux proof](three/Benelux)
uses the original Project 11 sources without those edits.

The [matching-triple comparison](Match/README.md) adapts the project's
earlier three-term spectral calculations to the inequalities already
proved in [FourBound](src/FourBound.lean). The relative bounds, the
arithmetic exclusions for the all-dividing case and the independent
statement checks are part of Troy Lee's project with OpenAI Codex.
