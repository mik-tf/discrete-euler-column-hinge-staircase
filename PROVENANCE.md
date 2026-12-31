# Provenance Record

- Paper slug: discrete-euler-column-hinge-staircase
- Version: 1.0
- Date: 2026-12-30
- Author model family: Gemini (Google)
- Referee model family: ChatGPT (OpenAI)
- Priority auditor model family: ChatGPT (OpenAI)

## Scope and independence

Gemini drafted the manuscript, code and Lean proofs under the author's direction. ChatGPT reviewed that work independently and corrected numerical examples, exposition, the C overflow guard and verification tests. The Lean library was unchanged. Challenge.lean lists twelve statement targets. The build log and signature comparison record the checks on the proof modules. The finite tests cover the ranges listed in the manuscript.

## Unformalized-Prose Lemma Inventory

1. Selector necessity and adjacency (new, checked by ChatGPT OpenAI). The forward differences strictly increase and the endpoint inequalities are automatic.
2. Pell enumeration (new application of classical unit arithmetic, checked by ChatGPT OpenAI). Multiplication by the norm-one unit gives the recurrence. At ties every test increment is integral.
3. Exact dimension and mixtures (new, checked by ChatGPT OpenAI). The longest stub and tail sums force constant increments. The common equality space at a tie has dimension one.
4. Load asymptotics (new, checked by ChatGPT OpenAI). The proved ratio bound gives a positive limiting tail fraction. Dividing compliance by the cube of link count gives the reciprocal limit.

## Cross-Family Adversarial Priority Audit

Priority auditor model family: ChatGPT (OpenAI)

The audit checked proof steps and intermediate estimates in [The shape of the ideal column](https://cs.nyu.edu/~overton/papers/pdffiles/cox_math_intell.pdf), equations (10) and (11). Orthogonality for volume-preserving perturbations leads to a squared mode proportional to cubed area. That condition uses an area-dependent stiffness and does not give the integer bound on a single spring increment. The [discrete model abstract](https://www.sciencedirect.com/science/article/pii/S0020768307001928) specifies regular sections and an elastic end support. The comparison with that article is limited to its stated scope. No matching selector was identified in the material examined. Priority remains unestablished.
