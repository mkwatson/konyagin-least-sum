# A sparse case of Konyagin’s least represented sum problem

Mark Watson

*Abstract.* Konyagin asked how few representations the least represented sum of a set $A\subseteq\mathbb Z/p\mathbb Z$ must have. We first observe that the coincidence law for pair sums already settles a sparse regime: for every fixed $m$, every set of at most $(\log p)^m$ residues has a sum with at most $\lceil\log p\rceil$ representations once $p$ is large. At that level this improves the lower bound of order $(\log p)^2/(\log\log p\,\log\log\log p)$ for the corresponding size threshold that follows from Radziejewska's estimate. The theorem of this note makes the law uniform in the degree. If $A$ has at most $(\log p)^d$ elements, some sum of two elements of $A$ has at most $\binom{2d}{d}$ ordered representations, simultaneously for $2\le d\le \tfrac1{1000}\log\log\log\log p$ once $\log\log p\ge2$. The range of $d$ is nonempty only for astronomically large $p$. The point is an explicit growing exponent with one common threshold. To obtain it we replace a compactness argument by a finite selection. We choose a block of coordinates in one experiment and then take two independent copies. A decreasing integer bounds the number of times we have to square the probability of the selected event. The proof is checked in Lean 4.

## 1. The question and the bound

Let $p$ be prime. For $\varnothing\ne A\subseteq\mathbb Z/p\mathbb Z$ put $n=|A|$ and
$$
 r_A(t)=|\{(x,y)\in A^2:x+y=t\}|,\qquad
 \nu(A)=\min_{t\in A+A}r_A(t).
$$
A pair of distinct elements contributes twice, a double once. Konyagin asks [L, Problem 5] whether there are absolute $C,\varepsilon>0$ such that $\nu(A)\le Cn^{1-\varepsilon}$ whenever $n<\sqrt p$ and $p$ is sufficiently large.

Write $X=\log p$, $Y=\log X$, with natural logarithms. The rectification theorem of Green and Ruzsa [GR, Theorem 1.3] gives
$\nu(A)\le\max\{1,nX^{-1/2+o(1)}\}$ in this range [LS, (2)]. Indeed, $|A+A|\le n^2/\nu(A)$, and in a set rectified to the integers the largest sum has just one representation. For sufficiently large $n\le 2^{(\log_2 p)^{1/5}}$, Łuczak and Schoen [LS, Corollary, p. 102] obtained $\nu(A)\le n\exp(-c(\log\log n)^2)$. Schoen and Shkredov [SS, Theorem 25] proved
$$
 \nu(A)\ll n\exp(-c_1(\log n)^{1/4})
 \qquad(n\le \exp(c_2\sqrt X))
$$
with absolute positive constants.

*Theorem.* There are an absolute constant $c>0$ and an integer $p_0$ such that for every prime $p\ge p_0$, every integer
$$
 2\le d\le c\log\log Y
$$
and every nonempty $A\subseteq\mathbb Z/p\mathbb Z$ with $|A|\le X^d$, there is a $t\in A+A$ with
$$
 r_A(t)\le B_d,\qquad B_d=\binom{2d}{d}.
$$
One may take $c=1/1000$ and $p_0=\lceil\exp(\exp 2)\rceil$. The interval of degrees first becomes nonempty when $\log\log Y\ge2000$.

Following Radziejewska [R, pp. 1–2], let $f_j(p)$ be the largest $N$ such that $\nu(A)<j$ for every $A$ with $1\le |A|\le N$. Thus
$$
 f_{B_d+1}(p)\ge\lfloor X^d\rfloor.
$$
Put $D=\lfloor(\log\log Y)/1000\rfloor$. For sufficiently large $p$ we have $D\ge2$ and $B_D+1\le 4^D+1\le(\log Y)^{(\log 4)/1000}+1=o(X)$. By monotonicity,
$$
 f_{\lceil X\rceil}(p)\ge\lfloor X^D\rfloor.                 \tag{1}
$$
The universal form of (1), that every $A$ with $1\le|A|\le X^D$ has $\nu(A)<\lceil X\rceil$, is checked in Lean as `KonyCor.Proved.exists_sum_below_log_ceiling`. Radziejewska uses binary logarithms. Since $\lceil X\rceil\le\log_2 p$ eventually, the first branch of [R, Theorem 1] applies at both $j=B_D+1$ and $j=\lceil X\rceil$. It gives $f_j(p)\gg jX/(Y\log Y)$. At $j=\lceil X\rceil$ her explicit lower bound has order $X^2/(Y\log Y)$. The ratio of (1) to that bound tends to infinity.

*Remark (a power saving in the sparse range).* The theorem also gives a fixed power saving, the form of Konyagin's question, for all sets of at most $X^D$ elements. Let $n\le X^D$ with $D\ge2$, put $L=\log n$ and $d=\max(2,\lceil L/Y\rceil)$. Then $d\le D$ and $n\le X^d$, so some sum has at most $B_d\le4^d\le16\,n^{(\log4)/Y}$ ordered representations. For $p$ large this is at most $16\sqrt n$. This consequence is also checked in Lean, as `KonyCor.Proved.exists_sum_with_sqrt_bound`.

For fixed $d$ the theorem follows from Watson [W, Theorem 1 and (2)]. Indeed, a counterexample would give at least
$$
 k=B_d/2+1
$$
unordered pairs at every attained sum, since each accounts for at most two orders. The first $h\ge1$ with $B_h/2\ge k$ is $H=d+1$. The coincidence law then gives $n\ge a_d X^H/Y^{2H}$ for sufficiently large $p$ depending on $d$. This already implies $f_{\lceil X\rceil}(p)/X^m\to\infty$ for every fixed $m$, by choosing $d>m$. The point of (1) is the specified growing exponent.

## 2. Selecting equal blocks

Fix $p,d,A$ in the stated numerical range and suppose $\nu(A)>B_d$. Then every attained sum has at least $k$ unordered representations. We have $n\ge4$ since $k\ge4$ and a first summand determines the second. Write $[a]E$ for sums of at most $a$ terms from $E\cup(-E)$, including the empty sum.

We will group elements of $A$ under representatives $R\subseteq A$, with errors in a set $E$. Put $m=|R|$. A *table* on $R$ gives each ordered input pair $k$ output pairs in $R^2$, distinct as multisets. In each column the output determines the input up to order, and the input and output sums differ by an element of $[n^3]E$. Initially $R=A$ and $E=\{0\}$. One can cycle the unordered pairs at each sum and use the first $k$ shifts as columns, ordering each output arbitrarily.

Our aim is to merge representatives until the errors generate the whole group using at most $n^3$ signed terms. To keep the number of possible errors small we need many differences between representatives that can all be expressed in terms of a few generators. The next lemma supplies the differences. Section 3 explains how the freedom to prescribe letters in their expressions gives the generators.

Here is the reason for the central binomial coefficient. Suppose $d=2$ and the two outputs in each column are labelled by complementary pairs of four positions. There are just three ways to divide the positions,
$$
 12\mid34,\qquad 13\mid24,\qquad 14\mid23.
$$
For example, with source letters $0,1,3,7$ and labels given by addition, the resulting pairs are $(1,10),(3,8),(7,4)$, all of sum $11$. A fourth distinct unordered output would force some block to carry two different labels. We will arrange just such a disagreement and cancel the letters on that block.

Set
$$
 J=16H4^d,\quad T=(J+1)H+d+1,\quad
 K=100(2^T+k+T+10),\quad u=10K4^T,\quad
 i=J4^Tu,\quad s=(i+2)^{i+1}.
$$
Call $x$ *linked* to $z\ne x$ at length $r$ if there are random words $U,V\in R^r$ with
$$
 x-z-\sum U+\sum V\in[n^i]E
$$
such that in either word separately any prescription on $a$ positions has probability at most $(P/m)^a$, where $P=\lceil s^6m^{1/H}\rceil$.

*Finite selection lemma.* If a table exists and $m\ge s$, then for some $r\le i$ at least $m/s^6$ letters are linked to another letter at length $r$.

*Proof.* Suppose otherwise. We give a finite version of the selection in [W, §§5–6]. An experiment starts with $q$ independent uniform letters $Q_1,\ldots,Q_q$ of $R$ and produces a root $x$ and a word $N_x$ of length $q-1$ such that
$$
 x+\sum N_x-\sum_{j=1}^q Q_j\in[qn^3]E.
$$
At first $q=1$ and the root is the source. To double an experiment apply a fixed column to two independent roots. Choose one output as the new root and append the other to the two old words. The complete output has at most $4^{q-1}$ preimages at length $q$, by induction using recovery up to order.

At a given record let $v(W)$ be the probability of its value of an observation $W$, always under the full uniform source law. Write $Q_S$ for the sources in positions $S$. For an observation of $a$ letters use the score
$$
 g_W(S)=\log v(W,Q_S)+aM+|S|(M-b),\qquad
 M=\log m,\quad b=M/H.
$$
Thus $g_x(S)=\log(m\Pr(x\mid Q_S))-b|S|$ at the observed values. Specifying a position costs $b$, and $g_x(S)\le M-b|S|$.

At depth $h$ put $q=2^h$, $w=K4^h$, $\epsilon=(2^h-1)u$, $\delta=M/J$ and $t_l=4^{d-l}\delta$. We keep a fixed block $I$ of size $l\le d$, an integer $j\ge0$ and an event of probability at least $e^{-w}$ on which
$$
 g_x(S)\le f+t_l,\qquad g_x(S)\le g_x(I)+\epsilon
 \quad\text{for all }S,\qquad f=(j-1)\delta.                 \tag{2}
$$
Initially take the sole position, $j=J+1$ and the whole space. We decrease $jH+l$ at every doubling by lowering the score level $j$ or, at the same level, shortening the block. The choice $H=d+1$ lets us reset the block size whenever the level drops. Its initial value is less than $T$, so we only need $h<T$. In particular
$$
 \epsilon'=2\epsilon+u\le4^Tu\le\min(\delta,\log s),
 \qquad 2q\log4\le u,\qquad 4q+3\le i.
$$

Take two independent copies of the selected event. Their blocks have the same size by construction. Let $B$ be their union, $Z$ the two roots and $F=g_Z$. Multiplication of probabilities gives
$$
 F(S)\le2(f+t_l),\qquad F(S)\le F(B)+2\epsilon.
$$
Apply all columns to $Z$. Write $x,y$ for the two output slots in any one column. Outside exceptions counted below we have
$$
\begin{aligned}
 g_x(\varnothing)&\ge-u,\\
 g_x(S)+F(B)&\le g_x(S\cap B)+F(S\cup B)+u,\\
 g_x(S)+g_y(V)+b|S\cap V|&\le F(S\cup V)+2u,\\
 F(S)+g_y(V)&\le F(S\cup V)+2u\quad(S\cap V=\varnothing).
\end{aligned}                                                   \tag{3}
$$

Here and below the estimates follow by counting cells. If $U,V$ each determine $C$ and together determine $W$, then
$$
 \mathbb E\frac{v(U)v(V)}{v(C)v(W)}\le1.
$$
Indeed replace $W$ by $(U,V)$ to increase the ratio. In each $C$-fibre the nonempty cells contribute the products of their row and column masses divided by the fibre mass. Including empty cells in this sum gives exactly the fibre mass. Also $\mathbb E[v(U)/v(W)]\le a$ if $U$ leaves at most $a$ possibilities for $W$, by splitting each $U$-fibre accordingly.

Apply Markov’s inequality at $e^u$. The first line of (3) uses the $m$ possible values of $x$, and likewise $v(Z)\ge e^{-u}/m^2$ off an exception. For the second line use $(x,Q_S),(Z,Q_B)$ with common observation $(x,Q_{S\cap B})$. For the third use $(x,Q_S),(y,Q_V)$ with common $Q_{S\cap V}$, then recover $Z$ from $(x,y)$ up to at most four choices. For the last use $(Z,Q_S),(y,Q_V)$ with common $y$ and $v(y)\le4^{2q}/m\le e^u/m$ by the preimage bound. Each test costs at most $5e^{-u}$ in probability.

If some slot has maximum score below $f$, lower $j$ by one. The first line of (3) ensures $j>0$. Use a maximizing block if it has size at most $d$. A larger one has score at most zero, so in that case the empty block is within $u$ of the maximum. In either case (2) holds with error $\epsilon'$ since $t_{l'}\ge\delta$ for the new size $l'$.

Otherwise choose for each slot a maximizing $S_x$ among subsets of $B$. The second line of (3) places it within $\epsilon'$ of the unrestricted maximum. Each maximum is at most $f+2t_l+2u$ by the third line applied to unrestricted maximizers, since the companion scores at least $f$ there. If $|S_x|<l$, keep $j$ and use this smaller block, as $t_{|S_x|}\ge4t_l\ge2t_l+2u$.

In the remaining case put $\lambda=2t_l+2u+2\epsilon'\le b/2$, using $t_l\le b/16$. The third line of (3) gives $b|S_x\cap S_y|\le\lambda$. The blocks are disjoint, hence partition $B$ into two parts of size $l$. The last line gives
$$
 F(S_x)-g_x(S_x)\le\lambda.
$$
If equal blocks carried equal letters, there would be at most $\binom{2l}{l}/2$ unordered outputs for $l>0$, and just one for $l=0$. Both are less than $k$. Thus two slots $x,z$ disagree on a common block $S$.

### Cancelling the block

Fix the two slots and $S$. Write $Q=Q_S$, let $W$ be the remaining sources and put $R_0=e^b$. At the records just found we have, for all subwords of the indicated lengths $a,c$,
$$
 \frac{v(x,Q,W_a)}{v(x,Q)}\le s(R_0/m)^a,\qquad
 \frac{v(x,(N_x)_c)}{v(x)}\le s m^{-c},\qquad
 \frac{v(x,z,Q)v(x)}{v(x,z)v(x,Q)}\le sR_0,                    \tag{4}
$$
and likewise for $z$. The first follows by adding the prescribed positions to $S$ in the score, the second by the preimage bound and $2u\le\log s$. For the third apply the cell estimate once more to $(x,z,Q),Z$ with common $(x,z)$. Since $v(x)\le e^u/m$ and $v(Z)\ge e^{-u}/m^2$, the ratio is at most
$\exp(3u+F(S)-g_x(S))\le e^b$ outside this further exception.

Let $\mathcal G$ be the event defined by (4) in both directions. Keep those records in $\mathcal G$ for which $\mathcal G$ occupies at least $1/s$ of each of the $(x,Q)$ and $(z,Q)$ fibres. Call this subset $\mathcal T$. In $\mathcal T$ keep only records whose $(x,z)$ fibre has at least a fraction $1/s$ in $\mathcal T$. Each of the three tests discards at most $1/s$ of the full space, by summing over fibres.

Fix surviving values $x\ne z$. Draw a base record uniformly from $\mathcal T$ with these endpoints. Given its $Q$, draw independently a record $a'$ from $\mathcal G$ with $(x,Q)$ fixed and a record $b'$ from $\mathcal G$ with $(z,Q)$ fixed, both uniformly. Subtraction cancels $Q$ and gives
$$
 x-z=\sum W(a')+\sum N_z(b')-\sum W(b')-\sum N_x(a')+e,
 \qquad e\in[4qn^3]E.
$$
Both words have length $4q-|S|-1\le i$ and $4qn^3\le n^i$.

Given the base record, a prescription on $a$ positions of $W(a')$ costs at most $s^2(R_0/m)^a$ by (4). For the other part we average over the base record. A particular $b'$ with its value of $Q$ has probability at most
$$
 \frac{s^2v(x,z,Q)}{v(x,z)v(z,Q)|\Omega|}
 \le \frac{s^3 R_0}{v(z)|\Omega|},
$$
where $\Omega$ is the doubled source space. The two factors of $s$ account for the restricted base and sampling fibres. At most $s m^{-c}v(z)|\Omega|$ records in $\mathcal G$ with endpoint $z$ satisfy a given prescription on $c$ positions of $N_z$. For $c\ge1$ the cost is therefore at most $s^4(R_0/m)^c$. For $c=0$ use probability one. Conditional independence and the uniform first bound give at most $(P/m)^{a+c}$ for a nonempty prescription. Interchanging the slots treats the other word.

This is a link of fixed length. By assumption fewer than $m/s^6$ first endpoints have one at that length, each of mass at most $e^u/m$. Thus for each choice of slots and block the disagreement, including the fibre losses, costs at most $4/s$.

### Keeping one choice

Write $N=2^{2q}$. Counting the slot pairs and source subsets in (3), (4) and the fibre tests gives total exceptional probability at most
$$
 (2k)^2(10N^2+4N)e^{-u}\le e^{K-u}.
$$
There are at most $2k(T+1)N\le e^K$ choices of a new slot, level and block. Both estimates use $q\le2^T$. The doubled event has probability at least $e^{-2w}$, and $u\ge4w$ gives
$$
 e^{K-u}+e^{K-4w}\le2e^{-3w}<e^{-2w}.
$$
Consequently one fixed choice gives a smaller cost on an event of probability at least $e^{-4w}$, as required at the next depth. The nonnegative integer $jH+l$ cannot keep decreasing. This proves the lemma. $\square$

## 3. Reducing the representatives

We include the elementary covering argument of [W, §§2–4], keeping track of the dependence on $i$. Put $L=\log(2n)$. At each stage let $\pi:A\to R$ fix $R$ pointwise and set $E=\{a-\pi(a):a\in A\}$. We first show that either $[n^3]E$ is the whole group or there is a table.

Join totals in $A+A$ whose difference belongs to $[4]E$. In a connected component $C$ take as columns the set
$$
 V=\left\{\sum_{r\in R}(a_r-r):\pi(a_r)=r\right\}.
$$
If a cell of $C\times V$ has a unique sum in this rectangle, fix its row $t$ and a selector $(a_r)$ giving its column. Every summand $a$ of every representation of $t$ equals $a_{\pi(a)}$. Otherwise replace it by $a_{\pi(a)}$ and change that selector to $a$. The row stays in $C$ and the changes cancel. Thus projection preserves all $k$ distinct pairs at $t$, and their projected sums lie in $C$. If this happens in every component, cycle all representative multisets in each component as before. A simple path costs at most $4n^2\le n^3$ signed errors, giving the table.

Otherwise choose a nonempty subrectangle $U\times V'$ with no unique sum and as few rows as possible. For $t\in U+jV'$ write $U_t=U\cap(t-jV')$, with $0V'=\{0\}$. If a row is missing from $U_t$, then $|U_t|\ge j+1$. Indeed this holds for $j=0$. For $j>0$ let $V_t$ consist of the columns occurring in expressions for $t$. By minimality $U_t\times V_t$ has a uniquely represented cell $(a,v)$. Its two entries cannot occur together in an expression for $t$, since an alternative in $U\times V'$ would then lie in $U_t\times V_t$. Hence $U\cap(t-v-(j-1)V')$ still misses the old row and also misses $a$. Induction gives at least $j$ rows besides $a$.

Take $j=n^2\ge|U|$. Now every row occurs at every total, so $jV'$ is invariant under a nonzero row difference. Primality gives $jV'=\mathbb Z/p\mathbb Z$, and $jV'\subseteq[n^3]E$.

### How many differences are needed?

Given a table, take all linked differences $F$ at the common length $r$ of the lemma. For $m<s$ use $F=R-R$ instead, since a table requires $m\ge2$. In both cases at least $m/s^6$ letters have a distinct partner. We claim there is a set $B$ of at most $s^{10}m^{1/H}L$ differences such that every member of $F$ is a signed subset sum of $B$ up to $[2n^{i+2}]E$. For $m<s$ take $B=F$. Otherwise take $B\subseteq F$ maximal with distinct subsets having sums separated by more than this error, meaning their difference lies outside $[2n^{i+2}]E$. Maximality gives the expression by adjoining one difference.

To bound $|B|$, form $r$ lists of $P$ independent uniform letters each. For each colour $z\in B$, draw the two words of its link. Replace a uniform position in each list by the corresponding letter of the first word, or by that of the second, using the same positions and background. Join the two resulting array sums by an edge of colour $z$. Their difference is $z$ up to $[n^i]E$.

Either modified array has density of second moment at most $2^r$ relative to the uniform law. Indeed, multiply the densities for two independent insertions of the same kind and average over the background. If their positions coincide on exactly $a$ specified lists, the product integrates to $m^a$ on agreement there and zero otherwise. The positions cost at most $P^{-a}$ and agreement costs at most $(P/m)^a$. Sum over the $2^r$ choices of lists. Hence any set meeting every edge of one colour has uniform array-sum probability at least $\rho=1/(4\cdot2^r)$, by Cauchy–Schwarz since one endpoint hits it with probability at least $1/2$.

With $b'$ colours available, repeatedly delete vertices incident to at most $\rho b'/2$ remaining colours. Charge their probability to each such colour. If all vertices disappear the charged vertices cover each colour, costing at least $\rho b'$ in total, a contradiction. In the remaining graph we can walk more than $\rho b'/2$ steps without repeating a colour.

Assign one of four symbols to each member of $B$ and walk in a largest class. Assume $B\ne\varnothing$. Orient the walk so at least $\rho|B|/16$ colours occur positively in the signed sum giving its displacement up to $[|B|n^i]E$. Record the two endpoint arrays and the class symbol. In the assignment overwrite negative colours by $00$ and positive ones by $10$ or $11$, with one free bit each.

These records determine the walk’s signs. In two accounts giving the same record no colour can have opposite signs. Moving negative terms across the equality of displacements therefore gives two subset sums differing by at most $2|B|n^i\le2n^{i+2}$ signed errors. Separation makes their subsets identical, so both sign sets agree. Restoring the class symbol recovers the assignment. Thus
$$
 4^{|B|}2^{\rho|B|/16}\le4^{|B|}\cdot4m^{2rP}.
$$
This proves the claim since $r\le i$, $P\le2s^6m^{1/H}$ and $2^i,i\le s$.

### Iteration and inversion

Draw edges between partners. In each nontrivial component keep the smaller colour class of a spanning tree and send every other vertex to a neighbour in that class. Keep isolated vertices. Composing with $\pi$ reduces $m$ by a factor at most $\theta=1-1/(2s^6)$. Each new offset is a signed subset sum of the current $B$ plus at most $n^{i+3}$ old signed offsets.

Starting with zero offsets, we must reach $[n^3]E=\mathbb Z/p\mathbb Z$ after some $a\le2s^6L$ reductions, since $1\le n\theta^a\le n\exp(-a/(2s^6))$ after $a$ reductions. The total number of generators collected is at most
$$
 s^{10}n^{1/H}L/(1-\theta^{1/H})\le 2Hs^{16} n^{1/H}L,
$$
using $1-\theta\le H(1-\theta^{1/H})$. Expanding offsets backwards, each coefficient in the final ball has absolute value at most $n^{3+a(i+3)}$ if each stage keeps its own generators. Counting coefficient choices gives
$$
 X\le 2Hs^{16} n^{1/H}L\log(2n^{3+a(i+3)}+1)
 \le s^{40}n^{1/H}L^3,                                      \tag{5}
$$
since $H\le i\le s$ and $s\ge1000$.

If $n\le X^d$, then $L\le HY$. Taking logarithms in (5) and using $H-d=1$ gives
$$
 Y\le H\big(40(i+2)^2+3\log H+3\log Y\big).
$$
This is impossible if $\sqrt Y\ge100(i+2)^3$, since $\log Y\le2\sqrt Y$ and $H\le i+2$. Indeed the definitions give $k\le4^d$, $T\le e^{40d}$ and $i+2\le e^{40T}$. Hence in the stated range
$$
 2\log100+6\log(i+2)\le440e^{40d}\le e^{1000d}\le\log Y.
$$
Exponentiating gives $\sqrt Y\ge100(i+2)^3$, the desired contradiction. $\square$

## 4. Formalization and questions

The statement in Lean is `Konyagin.exists_sum_with_few_representations` in `Konyagin/Statement.lean`. The proof in `Konyagin/Proved.lean`, named `Konyagin.Proved.exists_sum_with_few_representations`, has the same type by definitional equality. It uses `Konyagin.few_explicit` in `Konyagin/Endgame.lean` for the numerical range. Two kernels checked the proof, whose only axioms are `propext`, `Classical.choice` and `Quot.sound`. The comparison (1) is a deduction on paper.

How far can $d$ grow while the same binomial bound holds? The repeated squaring in the selection lemma makes $i$ doubly exponential in $d$. Can one select the two blocks with a smaller loss? Some growth of the ceiling is necessary. Taking $Q=D-1$ in [LS, Theorem 2] gives sets with $\nu(A)\ge2^{D-1}$ and $n\le(2\log_2 p)^{D-1}\le X^D$ for large $p$, since $D=o(Y)$ and $DY=o(X)$.

The upper limit $X^D=\exp(DY)$ is still $p^{o(1)}$. Can one obtain a fixed power saving for sets of size close to $\sqrt p$? This is the dense end of Konyagin’s question.

## References

[GR] B. Green and I. Z. Ruzsa, [Sets with small sumset and rectification](https://arxiv.org/abs/math/0403338), *Bull. London Math. Soc.* 38 (2006), 43–52.

[L] V. F. Lev, [Reconstructing integer sets from their representation functions](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v11i1r78/pdf#page=6), *Electron. J. Combin.* 11 (2004), R78.

[LS] T. Łuczak and T. Schoen, [On a problem of Konyagin](https://doi.org/10.4064/aa134-2-1), *Acta Arith.* 134 (2008), 101–109.

[R] M. Radziejewska, [A note on the minimal number of representations in $A+A$](https://math.colgate.edu/~integers/m16/m16.pdf), *Integers* 12 (2012), A16.

[SS] T. Schoen and I. D. Shkredov, [Additive dimension and a theorem of Sanders](https://arxiv.org/abs/1404.2044), arXiv:1404.2044 (2014).

[W] M. Watson, [Coincidence laws for finite sumsets and linear systems](https://doi.org/10.5281/zenodo.25589775), Zenodo (2026).
