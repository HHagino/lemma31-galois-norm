# Lemma 3.1 — a Lean 4 formalization

[![CI](https://github.com/HHagino/lemma31-galois-norm/actions/workflows/lean_action_ci.yml/badge.svg)](https://github.com/HHagino/lemma31-galois-norm/actions/workflows/lean_action_ci.yml)

A machine-checked (Lean 4 + Mathlib) formalization of the **algebraic core of Lemma 3.1**
of the paper

> *When is a Conditional Expectation a Galois Norm? A Homogeneity Criterion for Filtration
> Towers* — Hiromasa Hagino (2026). Zenodo DOI: [10.5281/zenodo.21231240](https://doi.org/10.5281/zenodo.21231240).

**Lemma 3.1 (paper).** If a finite group `G` acts on `(B, τ)` by trace-preserving
`*`-automorphisms, the averaging operator `P_G = (1/|G|) Σ_{g} α_g` equals the
`τ`-preserving conditional expectation onto the fixed-point algebra `B^G`.

This repository formalizes its **algebraic heart**, stripped of the trace/analytic dressing:
over a `k`-module `V` on which a finite group `G` acts `k`-linearly, with `|G|` invertible in
`k`, the averaging (Reynolds) operator `P v = |G|⁻¹ • Σ_{g} g • v` is the **projection onto the
`G`-invariants** — the defining skeleton of a conditional expectation.

## What is proved (`Lemma31full/Basic.lean`)

| Statement | Meaning |
|---|---|
| `avg_isInvariant`    | `P v` is `G`-invariant — `P` lands in `V^G` |
| `avg_of_isInvariant` | `P` fixes every `G`-invariant vector (uses `|G|` invertible) |
| `avg_idempotent`     | `P ∘ P = P` — `P` is a projection onto `V^G` |

The trace-preservation and the `B^G`-bimodule law (the remaining clauses of Lemma 3.1, which
promote the projection to *the* conditional expectation) are noted as future work; the
finite-dimensional abelian instance `V = k^X` recovers the paper's Lemma 3.3 formula
`P(e_x) = |G·x|⁻¹ Σ_{x'∈G·x} e_{x'}`.

## Build

```bash
lake exe cache get   # fetch prebuilt Mathlib (~5–6 GB on disk; do not run below ~2 GB free)
lake build           # compiles Lemma31full/Basic.lean
```

Mathlib is pinned to `v4.30.0` (Lean 4.30.0) in `lakefile.toml` / `lean-toolchain`. Only source
is tracked in git; the `.lake/` build cache (Mathlib + oleans) is `.gitignore`d, so a clone is
a few tens of KB and rebuilds Mathlib via `cache get`.

## Author

Hiromasa Hagino — Independent Researcher — ORCID [0009-0005-8190-6481](https://orcid.org/0009-0005-8190-6481).

<sub>GitHub Actions CI (from the Mathlib project template) builds this repo on push; enable it under
Settings → Actions → General, and Pages → Source → GitHub Actions if a docs page is wanted.</sub>
