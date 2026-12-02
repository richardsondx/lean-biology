# lean-biology

[![Lean](https://github.com/richardsondx/lean-biology/actions/workflows/lean.yml/badge.svg)](https://github.com/richardsondx/lean-biology/actions/workflows/lean.yml)
[![Lean 4](https://img.shields.io/badge/Lean-v4.36.0-blue)](https://github.com/leanprover/lean4/releases/tag/v4.36.0)
[![License: MIT](https://img.shields.io/badge/License-MIT-yellow.svg)](https://opensource.org/licenses/MIT)

Biology in Lean: checked definitions for sequences, the genetic code, inheritance, and evolution.

## Where it sits

| **UPSTREAM** · [Mathlib](https://github.com/leanprover-community/mathlib4) ↑ |
| --- |
| Mathlib gives the base: probability, combinatorics, and algebra. This library builds on that base. |
| **THIS PROGRAM** · [Science in Lean](https://github.com/richardsondx/science-in-lean) |
| This library is one of the nine libraries of Science in Lean. The floor of biology comes first. |
| **ADJACENT** · [Physics in Lean](https://github.com/richardsondx/physics-in-lean) → · [Physlib](https://github.com/leanprover-community/physlib) → · [CSLib](https://github.com/leanprover/cslib) → · [lean-ecology](https://github.com/richardsondx/lean-ecology) → · [lean-medicine](https://github.com/richardsondx/lean-medicine) → |
| Physics in Lean, Physlib, and CSLib cover physics and computer science. Ecology and medicine build on biology. This library is separate from all of them. It builds the checked layer for sequences, the genetic code, inheritance, and evolution. |

## Part of Science in Lean

This project is part of [Science in Lean](https://github.com/richardsondx/science-in-lean). Science in Lean builds the Lean libraries that the sciences need. Lean checks every definition in the program.

## Phases

- Floor: the first definitions, so a claim in this field can be stated in Lean.
- Core: the main textbook results for each part of the coverage tree.
- Advanced: research level results, with no fixed end date.

The full phase list sits in [COVERAGE.md](COVERAGE.md).

## Charter

Steward maintains this repo under [CHARTER.md](CHARTER.md). The charter sets the health bounds: CI green, sorry count 0, and axioms inside the allowlist only.

## License

MIT. See [LICENSE](LICENSE).
