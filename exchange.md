# Necessary conditions for a gap between relaxed and strict covering

This is a separate elementary argument for arbitrary finite sets of odd prime moduli $D$ and odd prime targets $P$. It is not part of the finite Lean certificates. The motivating question is [Hughes, Question 6(2)](https://mathdiscoveries.org/walkthroughs/goldbach-residue-coverings).

Assume some relaxed cover exists and **no** strict cover exists. Consider any relaxed cover. Say that a target is private to a modulus if no other modulus covers it.

## A zero residue forces two private targets elsewhere

1. Exactly one modulus $q$ has residue zero. Without a zero the cover would be strict. If two or more moduli have zero, cyclically permute those moduli and have each cover its successor. Each old zero class could only cover its own prime. Every reassigned residue is nonzero, giving a strict cover.
2. The prime $q$ belongs to $P$ and is private to itself. Otherwise its residue could be replaced by 1.
3. For every $d\in D$ other than $q$, the targets private to $d$ occupy at least two different classes modulo $q$. If they lie in one class, give that class to $q$ and make $d$ cover $q$. The class is nonzero because $q$ was covered by itself. If no target was private to $d$, use residue 1 for $q$.

In particular $|P|\ge 2|D|-1$. There is a spacing restriction when $3\in D$ and $q\ne3$. The nonzero residue at 3 must miss $q$. For any $d\notin\{3,q\}$, the targets private to $d$, other than 3, are therefore congruent to $q$ modulo 3. They are odd and congruent modulo $d$. Their pairwise differences are multiples of $6d$. At most one $d$ can have 3 as a private target. For every other such $d$, the largest target must be at least $5+6d$.

## Reassigning several moduli at once

Fix any $S\subseteq D\setminus\{q\}$ of size $k\ge2$. Keep the residues outside $S\cup\{q\}$, give $q$ any nonzero residue, and remove the assignments of $S$. Let $H$ be the targets still uncovered. This includes $q$.

**Claim.** Suppose we can find $t$ disjoint pairs of targets in $H$, each pair congruent modulo its own distinct modulus in $S$. If $0\le t\le k-2$ and $|H|\le k+t$, a strict cover exists.

**Proof.** Use the chosen $t$ moduli to cover their respective pairs. A common residue cannot be zero since two different primes cannot both be divisible by the same prime. At most $k-t$ targets remain, and there are $k-t\ge2$ unused moduli. Assign each remaining target to a different unused modulus, avoiding equality. To see why this is possible, consider any subset of the remaining targets. For a singleton at most one modulus is forbidden. For two or more targets, every modulus can accept at least one of them. Hall's condition follows. Choose residue 1 for any unused moduli. All assigned residues are nonzero. ∎

Taking $t=0$ forces $|H|\ge k+1$ under our initial assumption. If $k\ge3$ and $|H|=k+1$, then all targets in $H$ have distinct residues modulo every $d\in S$. A single collision would give the claim with $t=1$. In particular $k+1\le\min S$ in that case.

## A check at the first small separation

Take $D=\{3,5,7\}$ and the five odd primes through 13. The residues $(2,3,0)$ give a relaxed cover. Modulo 7 the targets private to 3 include 5 and 11, and those private to 5 include 3 and 13. Each pair has distinct residues. The bound $|P|\ge 2|D|-1$ is tight.

There is no strict cover through 13. The modulus 3 must cover either $\{5,11\}$ or $\{7,13\}$ for a useful nonzero choice. In the first case the remaining targets are $\{3,7,13\}$. A nonzero class modulo 7 covers at most one of them and cannot cover 7, so the only possible pair is 3 and 13 modulo 5, leaving 7 to itself. In the second case $\{3,5,11\}$ are distinct modulo both 5 and 7, so two classes cannot cover all three. A zero class in a strict cover is useless and can always be replaced by a nonzero one.

These are local repair tests. Failure of a test does not rule out a different strict cover, and the general equality for all prime bounds at least 11 remains unresolved here.
