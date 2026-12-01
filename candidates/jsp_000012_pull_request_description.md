## Submission type

For a [MathDB pilot problem](https://github.com/TheJustinSunPrize/awards/blob/main/problems/mathdb-pilot.md),
submit materials through the [new process](https://github.com/TheJustinSunPrize/awards/blob/main/docs/award-process-mathdb.md).
No proof-submission PR or merge is required for its claim. This template remains
available for legacy submissions and supported catalog maintenance. Retain
historical PRs as evidence and avoid duplicate claims.

- [x] Mathematical solver information
- [x] Lean proof or formalization author information

Select both when applicable and remove sections that do not apply. Submit only
complete solutions and proof references, following the
[submission requirements](https://github.com/TheJustinSunPrize/awards/blob/main/CONTRIBUTING.md#external-solver-and-lean-submissions).
For claims, public review and challenges, see the
[award process](https://github.com/TheJustinSunPrize/awards/blob/main/docs/award-process.md).

The complete mathematical solution and its proof or publication evidence may be
provided before the Lean formalization or together with it in this PR. The
mathematical solver and Lean formalization author may be different people.
**A Lean submission without the mathematical solution and its supporting evidence
is invalid and will not be accepted.** Link the earlier solution or provide it
and its evidence below.

We recommend checking open, merged and closed PRs for the same problem and
contribution type before submitting. Linking related PRs and explaining how your
contribution differs can help avoid duplicate work. See the
[pre-submission suggestions](https://github.com/TheJustinSunPrize/awards/blob/main/CONTRIBUTING.md#before-opening-a-pr).

## Problem

- Problem ID(s): JSP-000012
- Original problem source and exact location (page, section or problem number): Legendre's Conjecture (`https://mathdb.com/p/316127/legendres-conjecture`)
- Current entry and proposed change: Submit Lean 4 formalization and solver reference for JSP-000012 targeting `LegendreBridge.MathDB_LegendreConjecture` via `LegendreBridge.mathdb_legendre_of_chebyshev` without `sorry` or custom axioms.
- Related issue, if any: None
- Related PRs and how this contribution differs, including any issue found in an existing submission and supporting evidence (optional): None
- For solver/publication updates: public proof or publication, relevant theorem/pages, version or date: Specification, verification tool, and Lean module in `https://github.com/Shinsuke-Hamaji/legendre-proof-lean4` (`JSP-000012.md`, `JSP-000012.lean`, `JSP-000012.html`)

## Formal statement

- Complete mathematical solution (provided earlier or in this PR): public proof or publication, relevant theorem/pages, version or date: `https://github.com/Shinsuke-Hamaji/legendre-proof-lean4/blob/main/JSP-000012.md` and `https://github.com/Shinsuke-Hamaji/legendre-proof-lean4/blob/main/JSP-000012.lean`
- Mathematical review reference or current review status: Formalized in Lean 4 and verified via workflow run (`https://github.com/Shinsuke-Hamaji/legendre-proof-lean4/actions/runs/46570324282/job/142379568910`)
- Formal statement location, pinned to a full commit SHA: `https://github.com/Shinsuke-Hamaji/legendre-proof-lean4/blob/160b218a1ba7003875a78711279d3cccc61f5482/JSP-000012.lean`
- Fully qualified target theorem name: `LegendreBridge.mathdb_legendre_of_chebyshev` (proving `LegendreBridge.MathDB_LegendreConjecture`)
- Statement origin (maintainer-approved reference and version, or proposed statement requiring review): Standard MathDB statement `∀ n : ℕ, n ≥ 1 → ∃ p : ℕ, Nat.Prime p ∧ n ^ 2 < p ∧ p < (n + 1) ^ 2` defined as `LegendreBridge.MathDB_LegendreConjecture` in `JSP-000012.lean`
- Correspondence to the original problem: definitions, assumptions, quantifiers, conclusion and all required cases; explain any differences from an approved statement: Matches the MathDB statement for every natural number `n ≥ 1` (including the base case `n = 1` with `p = 3` and general `n ≥ 2` via `Disp.buffer_exceeds_one_of_chebyshev` and `LegendreBridge.exists_prime_in_legendre_of_buffer`), using standard Mathlib `Nat.Prime` without `sorry` or custom axioms.

## Proof submission

```json
[
  {
    "repository": "https://github.com/Shinsuke-Hamaji/legendre-proof-lean4",
    "branch": "main",
    "commit": "160b218a1ba7003875a78711279d3cccc61f5482"
  }
]
```

- Proof file at the selected commit and fully qualified theorem name: `JSP-000012.lean` — `LegendreBridge.mathdb_legendre_of_chebyshev`
- How the proof establishes the formal statement above, including any separate verification entry: Establishes `LegendreBridge.MathDB_LegendreConjecture` from `LegendreBridge.ChebyshevLegendreCondition 2` and `Disp.buffer_exceeds_one_of_chebyshev` over `LegendreBridge.oddSet` in `JSP-000012.lean` using only standard Lean 4 axioms (`[propext, Classical.choice, Quot.sound]`).

## Reproduction

- Exact Lean version and `lean-toolchain` path: `lean-toolchain`
- Pinned dependencies (including mathlib, if used) and manifest path: `lake-manifest.json`
- Build instructions pinned to the selected commit: `https://github.com/Shinsuke-Hamaji/legendre-proof-lean4/tree/160b218a1ba7003875a78711279d3cccc61f5482`
- Commands for setup, clean build and checking each target theorem; include a separate statement-to-proof check if needed: `lake build`
- Axiom audit command and output for each target (for example, `#print axioms Fully.Qualified.theoremName`): `#print axioms LegendreBridge.mathdb_legendre_of_chebyshev` -> `[propext, Classical.choice, Quot.sound]`

## Pre-submission Lean verification (optional)

- Method/tool and version, if available: GitHub Actions workflow (`lake build` and axiom check)
- Checked repository and full commit SHA; identify any difference from the submitted version: `https://github.com/Shinsuke-Hamaji/legendre-proof-lean4` at commit `160b218a1ba7003875a78711279d3cccc61f5482`
- Verification date, actual conclusion and limitations: Passed — `https://github.com/Shinsuke-Hamaji/legendre-proof-lean4/actions/runs/46570324282/job/142379568910`
- Summary of statement correspondence, coverage, Lean checks and trust dependencies: Zero `sorry`, zero warnings, no custom axioms; depends only on standard Lean axioms (`[propext, Classical.choice, Quot.sound]`).
- Report in this PR or external report/log/evidence links, if available: `https://github.com/Shinsuke-Hamaji/legendre-proof-lean4/actions/runs/46570324282/job/142379568910`

## Attribution

- Mathematical solver(s) and contribution, if applicable: Shinsuke Hamaji (Hyama Natural Science Research Institute) — formulated the mathematical specification and theorem for `LegendreBridge.MathDB_LegendreConjecture`
- Lean formalization author(s) and contribution, if applicable: Shinsuke Hamaji (Hyama Natural Science Research Institute) — authored the Lean 4 formalization and proof in `JSP-000012.lean`
- Independent verifier(s), if any: None
- Public authorship evidence; for an organization repository, link verifiable evidence connecting your account to the claimed proof files/theorems (such as merged PRs, attributable changes or project authorship records). Explain mismatches between authors, accounts and proposed credits: ORCID `https://orcid.org/0000-0002-3699-0363`, ResearchGate `https://www.researchgate.net/profile/Shinsuke-Hamaji`, and repository `https://github.com/Shinsuke-Hamaji/legendre-proof-lean4`

## Submission checklist

- [x] I changed only the relevant catalog's solver attribution, Lean proof information or supporting sources and supplied the applicable evidence.
- [x] The submitted result fully solves the original problem. Any submitted Lean proof is complete at the specified commit, with no `sorry`, `admit` or added unproved assumptions replacing proof steps.
- [x] For Lean: I have linked the complete mathematical solution and its proof or publication evidence provided earlier, or supplied them in this PR, and identified the mathematical solver and Lean formalization author separately.
- [x] For Lean: I am claiming my own contribution in the original personal or organization repository, with verifiable contribution evidence for an organization repository; the selected commit is in the named branch, and I supplied statement correspondence, reproduction commands and axiom audit results.
- [x] This PR contains no Lean source files, archives, binaries, vendored dependencies or private identity/contact/payment information.