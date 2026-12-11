# Uniform 2-adic trace separation by finite quotients and Galois extensions

The paper's link is on the [front page of this repository](https://github.com/david44hello/paper_effective-shafarevich-isogeny-northcott-abelian-varieties).

Both statements assume two continuous representations by invertible n by n
matrices over the 2-adic integers. Their traces must differ at some group
element. For a Galois extension E/K and representations of Gal(E/K), the
first result gives a finite Galois intermediate extension L/K. The second
constructs a finite quotient for a group with a topology. The degree in the
first result and the quotient order in the second are each below 2^(2n²).
Both give a nonempty conjugation-stable subset on which every lift has
unequal traces.

These are steps in the proof of Theorem 1.3(2) in Section 5. Obtaining a
prime with the desired property requires additional arguments.

Read the [proof guide](WHAT_TO_READ.md) for the exact divisibility test
and the separate role of the conditional proofs.

## How to verify

Install Lean using elan and install Python 3. Run this command in `lean/`.

```sh
bash scripts/check.sh
```

It builds the project and checks the axiom reports against the claim map.
The final line on success is

```text
PASS Build, source scan and mapped declaration audit.
```

Copyright (C) Dave Goel 2026--now. Licensed under the Apache License, Version 2.0.
