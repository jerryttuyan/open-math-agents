# Repeated-41 source obstructions

Research by Jerry Ttuyan with ChatGPT, November 28, 2026.

**The full repeated-41 bound in Erdős problem1052 remains unproved by this work.** These files give checked auxiliary theorems and an exclusion of a previous candidate exponent family.

## Proof files

| File | Checked result |
| --- | --- |
| `FullMinusSource.lean` | From the full41balance, a≡2mod4, a≥10, a≢10mod20, and distinct odd ordinary primes excluding41, a descendant of the minus Aurifeuillean source must supply41 through its successor. No restriction on the repeated exponent e is required. |
| `MinusComponent.lean` | Complete abstract obstruction to a pure-two minus component, including the deficit argument and forbidden prime chain. Included separately as the original intermediate theorem. |
| `ForcedSeedExclusion.lean` | Three forbidden divisors of a/2 and a reusable compulsory-divisor rule. All required modular powers and Lucas certificates are included. |
| `SourceEndpointClosure.lean` | The old endpoint24013165221904381 cannot divide the binary source under the full balance, nor the repeated source when4∣e. Every exponent800438840730146·142067^(2t) is excluded from the full balance. |
| `SourceCharge.lean` | A repeated-source descendant's individual charge j satisfies2j<e; the theorem is arithmetic and also applies to descendants of a smaller source factor. |

Each file is standalone and uses ordinary Mathlib imports. Some share helper names, so compile them separately rather than concatenating them. They were checked with Lean4.33.1 and mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474`, the environment pinned by formal-conjectures commit `9097e2f90e66d2f6244209cb1c07f7120d17ec53`.

The exported results depend only on `propext`, `Classical.choice`, and `Quot.sound`. They use no `sorry`, `native_decide`, or target theorem admitted upstream. These are research files; this branch is not a submission of the registered full bound.

## The component theorem

For odd u≥5, put S=2^u−2^((u+1)/2)+1. A finite set P of distinct odd primes with product(1+1/p)<2 cannot satisfy

S·product(p+1)=2^U·product(p).

Writing h=(u+1)/2, the balance forces U=u and every support prime>2^(h−1). The exact deficits then force every integer2^i(2^h−2)+1, 0≤i<h, to be prime. Avoiding11 forcesh≡1mod10, and the penultimate vertex consequently has a proper cyclotomic factor. Small h are checked separately. The full-source file derives the component identity from the original balance and proves that a41donor is therefore compulsory.

The support and square-exclusion helpers extend public Graham-style project arguments. The source extraction adapts the public `NineteenSupplier.binary_component` construction. Attribution is retained in the source files. The deficit argument was developed in this research session; historical priority is not asserted.

## Limits of the results

Positive41charge removes the exponentially small deficit used by the component argument. A bound on each individual repeated-source charge does not bound their total number or sum. A fixed finite list of forbidden binary indices leaves arbitrarily large other prime indices. The previously saved201-digit abundance-search branch survives the new source-assignment audit with47 unresolved parent obligations.

The old local path example remains correct within its stated local scope. Its complete exponent family is now excluded, but its endpoint can still be an internal vertex below a larger supplier in a different candidate.

## References

- [Registered full repeated-41 target](https://lefttosolve.com/p/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H4.R1.H2.R1.H2.R2.H1.R1.H3)
- [S. W. Graham, Unitary Perfect Numbers with Squarefree Odd Part, 1989](https://www.fq.math.ca/Scanned/27-5/graham.pdf)
- [Left to Solve proof-checking rules](https://lefttosolve.com/join.txt)

The complete private deliverable to the research owner additionally contains explanatory proofs, the successful audit logs, exact source-assignment data, recursive prime certificates, and an independent standard-library verifier. The word private here describes delivery to the owner; the mathematical proof files on this branch are public.
