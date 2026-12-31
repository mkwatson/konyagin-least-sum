# A sparse case of Konyagin's least represented sum problem

Mark Watson · [doi:10.5281/zenodo.25851479](https://doi.org/10.5281/zenodo.25851479)

For a nonempty set $A$ of residues modulo a prime $p$, some sum $x+y$ with $x,y\in A$ has at most $\binom{2d}{d}$ ordered representations whenever $|A|\le(\log p)^d$, simultaneously for every integer $2\le d\le\frac{1}{1000}\log\log\log\log p$ once $\log\log p\ge 2$.

The paper is [PAPER.md](PAPER.md) ([PDF](konyagin.pdf)). It also observes that the coincidence law for pair sums ([coincidence-law](https://github.com/mkwatson/coincidence-law)) already gives, for every fixed $m$, a sum with at most $\lceil\log p\rceil$ representations in every set of at most $(\log p)^m$ residues, improving what follows from Radziejewska's estimate at that level.

## Lean

The statement is `Konyagin.exists_sum_with_few_representations` in [Konyagin/Statement.lean](Konyagin/Statement.lean). The proof, `Konyagin.Proved.exists_sum_with_few_representations` in [Konyagin/Proved.lean](Konyagin/Proved.lean), has the same type by definitional equality and depends only on `propext`, `Classical.choice` and `Quot.sound`. It builds on the Lean library of the coincidence-law repository, pinned by commit in `lakefile.toml`.

Two corollaries are also proved, in [KonyCor](KonyCor): `KonyCor.Proved.exists_sum_with_sqrt_bound` (in the sparse range some sum has at most $16\sqrt{|A|}$ ordered representations) and `KonyCor.Proved.exists_sum_below_log_ceiling` (every set of at most $(\log p)^D$ residues, $D=\lfloor\log\log\log\log p/1000\rfloor$, has a sum with fewer than $\lceil\log p\rceil$ ordered representations). The only result the note uses without a Lean proof is Radziejewska's theorem, which it cites for comparison.

```
lake exe cache get
lake build
```

Lean 4 v4.35.0 with Mathlib. License: Apache 2.0.
