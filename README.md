# Odd-prime residue coverings at 23, 31 and 59

[中文说明](#中文说明) · [Integer certificates](certificates.json) · [Lean for 23 and 31](Cover.lean) · [Lean for 59](Cover59.lean) · [Exchange argument](exchange.md)

For each odd prime $d\le y$, choose one residue $a_d$ modulo $d$. A target odd prime $p$ is covered if $p\equiv a_d\pmod d$ for at least one allowed $d$. In the strict variant the covering modulus must also satisfy $d\ne p$. The endpoint $z$ is itself an odd prime. Write $z^*(y)$ and $Z(y)$ for the largest endpoints through which all odd primes are covered in the relaxed and strict variants, respectively.

| $y$ | $Z(y)$ | $z^*(y)$ | Odd primes covered | First impossible prime endpoint | Certificate leaves |
|---:|---:|---:|---:|---:|---:|
| 23 | 157 | 157 | 36 | 163 | 7 |
| 31 | 211 | 211 | 46 | 223 | 17 |
| 59 | 701 | 701 | 125 | 709 | 93 |

These computations address three finite cases of Question 6(1) in Tyler B. Hughes, [*Exact Residue Coverings of the Odd Primes for Moduli up to 53*, edition 5, 6 December 2026, p. 7](https://mathdiscoveries.org/static/papers/goldbach-residue-coverings/2026-12-06-v5/goldbach-residue-coverings-2026-12-06-v5-paper.pdf#page=7). The definitions and weighted upper-bound method follow that [work](https://mathdiscoveries.org/walkthroughs/goldbach-residue-coverings). The code and certificates here were developed independently. See also the [author's repository](https://github.com/mathdiscoveries/goldbach-residue-coverings).

## Strict witnesses

Read each row in increasing order of the odd prime moduli from 3 through $y$.

```text
d     3  5  7 11 13 17 19 23 29 31 37 41 43 47 53 59
23    2  2  5  7  5  9  3 13
31    2  2  5  9  8  7  3 20 23 13
59    2  2  6 10  8 11  8 15 19  3  2 31 34  3  6 34
```

No entry is zero, so a prime cannot cover itself. The scripts test every target. The first missing prime in a row only limits that row. The upper bound must exclude every possible row.

## Relaxed upper bounds

Assume all odd primes through the next endpoint can be covered. Split on the residues of the first few moduli, including zero. Each leaf lists a prefix and a set of weighted target primes that the prefix misses. Give all other targets weight zero. For each remaining modulus $d$ compute

$$
C_d=\max_{0\le r<d}\sum_{p\equiv r\bmod d} w_p .
$$

A complete covering requires $\sum_p w_p\le\sum_d C_d$, even if some targets are counted several times on the right. Every listed leaf strictly violates this inequality. The prefixes exhaust all choices. At 59, there are seven leaves of depth 2, 53 of depth 3 and 33 of depth 4. Finding weights used linear programming. The proof only checks integer inequalities.

For example, at 23 fix $a_3=2$ and $a_5=4$. The uncovered primes 7, 31, 37, 43, 61, 67, 97, 103 and 127 have weight one each. The capacities for 7, 11, 13, 17, 19 and 23 are 2, 2, 1, 1, 1 and 1. Even without overlap, eight slots cannot cover nine targets.

## Reproduce

Python 3.10 or later, standard library only. The first command rechecks all three strict witnesses, consecutive prime endpoints, prefix trees and upper bounds. The second verifies a separate arithmetic example.

```sh
python verify.py
python example709.py
```

For the formal proof use Lean 4.36.0 and the Mathlib revision pinned in [lakefile.toml](lakefile.toml). From this directory with Elan and Git available, run the two Lean files separately. Each is self-contained apart from Mathlib and repeats the small abstract checker. They are independent entry points and should not be imported together.

```sh
lake update
lake exe cache get
lake env lean -DautoImplicit=false -DrelaxedAutoImplicit=false --tstack=131072 Cover.lean
lake env lean -DautoImplicit=false -DrelaxedAutoImplicit=false --tstack=131072 Cover59.lean
```

The declarations `PrimeCover.exact23`, `PrimeCover.exact31` and `PrimeCover.exact59` quantify over both values of `strict : Bool`. To inspect dependencies, append `#print axioms PrimeCover.exact59` to a copy of the second file, and likewise for 23 and 31 in the first file. The larger file can take several minutes. Neither the solver nor the JSON is trusted by the Lean proof. The Lean definitions and the correspondence with the cited mathematical problem can be checked directly at the top of each file.

## A Goldbach example

A second witness for 59 changes the final two residues to 52 and 35. Simultaneously imposing these congruences and even parity gives an arithmetic progression. One member is

$$
5\,577\,754\,637\,474\,787\,112\,652
=709+5\,577\,754\,637\,474\,787\,111\,943.
$$

For any smaller odd prime $p$, the difference from the even number is divisible by a covering modulus and exceeds that modulus. Subtracting 2 leaves an even number greater than 2. A Lucas certificate verifies the larger summand, so **709 is the smallest possible prime summand**. The [example script](example709.py) checks this separately from the Lean theorems.

## Scope and provenance

Published by [Ununi1](https://github.com/Ununi1) on 13 December 2026. The search, proof development, verification scripts and exposition were AI-assisted using OpenAI Codex. This is a computational research note open to independent checking. No priority claim or peer review is asserted. The three exact values leave the general equality question and the binary Goldbach conjecture open.

## 中文说明

每个不超过 $y$ 的奇素数模数只选一个余数。目标是让从 3 开始的所有奇素数，尽量长地连续落入这些余数类。宽松规则允许用模数覆盖它自己，严格规则要求两者不同。

我们得到 $Z(23)=z^*(23)=157$、$Z(31)=z^*(31)=211$、$Z(59)=z^*(59)=701$。下界由具体余数给出。上界从“下一个素数也能一起覆盖”倒推，把所有选法分成 7、17 和 93 个分支，分别用整数权重证明容量不足。两个方向合起来才确定了极值。

这三项对应[原研究](https://mathdiscoveries.org/walkthroughs/goldbach-residue-coverings)列出的有限情形。上面的偶数是最小加数为 709 的实际例子。余数覆盖只限制小素数能否参与分拆，无法据此判定所有偶数都能分拆。欢迎独立核验。
