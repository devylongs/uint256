# Lean 4 Verification of Holiman’s `uint256`

This fork adds independent Lean 4 proofs for arithmetic in Holiman’s Go
`uint256` library. The first proof covers the arithmetic of
`(*Int).AddOverflow` for every pair of 256-bit inputs.
[Upstream repository](https://github.com/holiman/uint256)

## What the proof establishes

Given unsigned 256-bit inputs `x` and `y`, the model returns:

- The low 256 bits of the exact sum, `(x + y) mod 2^256`.
- An overflow flag that is true exactly when `x + y ≥ 2^256`.

[Lean theorem `addOverflow_correct`](Uint256Verification/AddOverflow.lean#L70) ·
[Go implementation at commit `908714a`](https://github.com/holiman/uint256/blob/908714a05a47b8b11fb1738cb8adf6930d7acaab/uint256.go#L233-L241)

## Check the proof

Install Elan, then run the build from the repository root. Elan uses the
Lean 4.32.2 version pinned in `lean-toolchain`. The build requires no external
Lean packages. [Elan installation](https://lean-lang.org/install/)

```sh
cd verification
lake build --wfail
```

The GitHub Actions workflow runs the same proof build on pushes and pull
requests. [Workflow configuration](../.github/workflows/lean-proofs.yml)

## Proof approach

The model follows the Go implementation's four `bits.Add64` calls, from the
least significant word to the most significant. For each call, the sum of the
two input words and the incoming carry equals the returned word plus 2⁶⁴ times
the outgoing carry. Weighting the four equations by their place values cancels
the intermediate carries. The exact 256-bit input sum is then the wrapped
result plus 2²⁵⁶ times the final carry.

## Scope

The link between the Lean model and Go comes from a manual review of the four
assignments at the pinned upstream commit and the standard library's arithmetic
contract. The theorem applies to the Lean model. Its scope excludes Go pointer
behavior and the compiled binary. For in-place calls, the source review checks
that each assignment writes only the word it just read, leaving higher words
available to subsequent additions. [`math/bits.Add64` contract](https://pkg.go.dev/math/bits#Add64)
