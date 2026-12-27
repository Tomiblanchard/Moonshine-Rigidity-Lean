# A fixed-point-free rotation of a binary regular module

**Tomi Blanchard and Selim Chehimi**

Lean proves the regular-module step in Proposition 89.3 of *The arithmetic rigidity of monstrous moonshine*. The application to the Monster and the full proposed classification still require independent mathematical review.

## What is proved

Index the eight binary coordinates by an elementary abelian group of order eight. A subgroup of order four divides the coordinates into two halves. Suppose that translations preserve a quadratic form, its polar form is nonsingular and the first half spans a totally isotropic subspace for that polar form.

The proof chooses a translation matching the two halves. On each matched pair it sends $(u,v)$ to $(v,u+v)$. This simultaneous rotation preserves the quadratic form, has cube equal to the identity and fixes only zero. Translations within each half commute with it. Translations interchanging the halves conjugate it to its inverse.

The challenge checks isotropy by pairing the origin basis vector with the four basis vectors in its half. Translation invariance gives all pairs in that half. The proof uses the actual pairing to choose the match. A parity argument about the number of Sylow subgroups would be insufficient.

## What Comparator checks

The [challenge](Challenge.lean) states `Moonshine.binary_rotation` in binary coordinates using only Std. Its one `sorry` marks the theorem to be compared. The [solution](Solution.lean) proves the same statement using [the rotation construction](Rotation.lean). Neither proof module imports the challenge. [Metadata](formalization.yaml) describes the precise scope.

The [remaining companion lemmas](Rigidity.lean) build separately. Across the two proof libraries there are 247 named theorem declarations, including intermediate steps. They cover character separation, selected partition and exterior-product calculations, lifting and splitting arguments, graded propagation under explicit hypotheses, rotation and plane lemmas, and consistency checks on supplied census data. Comparator targets only the rotation theorem. The identification of the relevant Monster embedding, the vertex algebra comparisons, analytic estimates, and completeness of the obstruction list are outside that theorem.

## Reproduction

Lean 4.38.0-rc2 with its own standard library. There are no third-party Lean dependencies.

From a fresh checkout, run the following commands in order. Use a new checkout for each clean Comparator run.

```sh
lake comparator --paranoid
lake build
```

The comparison allows only propositional extensionality, classical choice and quotient soundness. The challenge placeholder warning is expected. There are no proof placeholders in the solution or either proof library.

The argument and code were developed with substantial AI assistance using OpenAI Codex. No human verification is claimed. The repository is licensed under the [MIT License](LICENSE).
