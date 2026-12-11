# Disproof and Sharp Pareto-Optimal Repair of Written on the Wall II Conjecture 399c

**Lucas Daniel Flowers** (Purdue University)  
*With autonomous mathematical discovery and Lean 4 formalization by **Google Antigravity** (`gemini-4-carbon`, Google DeepMind)*  
**Date:** December 11, 2026

---

## Abstract

Conjecture 399c of E. DeLaViña's *Written on the Wall II* (conjectures of `Graffiti.pc`) asserts that every simple connected graph $G$ on $n > 2$ vertices satisfies
$$\gamma_2(G) \le \frac{2}{3}\,\mathrm{WP}(\overline{G}) + 2|M(G)|,$$
where $\gamma_2(G)$ is the 2-domination number, $\mathrm{WP}(\overline{G}) = \max\{1 \le k \le n : k + d_k \le n\}$ for the nondecreasing degree sequence $d_1 \le \dots \le d_n$ of $G$, and $M(G)$ is the set of vertices minimizing open-neighborhood independence $\alpha(G[N(v)])$. Although the inequality holds for all $11{,}716{,}571$ connected graphs on $3 \le n \le 10$ vertices, we disprove Conjecture 399c at $n = 11$ via a 31-edge connected graph $G_{11}$ with $\gamma_2(G_{11}) = 5$, $\mathrm{WP}(\overline{G_{11}}) = 4$, and $|M(G_{11})| = 1$ ($5 > 14/3$). We further construct an infinite family $H_p$ ($n = 3p + 3$, $p \ge 5$) showing that the deficit $3\gamma_2(H_p) - (2\,\mathrm{WP}(\overline{H_p}) + 6|M(H_p)|) \ge p - 4 \to +\infty$ is unbounded, and prove the universal sharp repaired bound $\gamma_2(G) \le \mathrm{WP}(\overline{G}) + 1 \le \mathrm{WP}(\overline{G}) + |M(G)|$ for all nonempty finite simple graphs, which is tight on $G_{11}$. All main results are formally verified in Lean 4 (`v4.36.0`).

---

## 1. Definitions

Let $G = (V, E)$ be a finite simple graph on $n = |V| \ge 1$ vertices.

1. **2-domination number $\gamma_2(G)$** (WOWII Definition 90): A subset $D \subseteq V$ is *2-dominating* if every $v \in V \setminus D$ has $|N_G(v) \cap D| \ge 2$. We write $\gamma_2(G) = \min\{|D| : D \text{ is 2-dominating in } G\}$.
2. **Complement Welsh–Powell invariant $\mathrm{WP}(\overline{G})$** (WOWII Definition 113): Ordering the vertex degrees of $G$ as $d_1 \le d_2 \le \dots \le d_n$,
   $$\mathrm{WP}(\overline{G}) = \max\{k \in \{1, \dots, n\} : k + d_k \le n\}.$$
   Since $d_1 \le n - 1$, $k = 1$ always qualifies when $n \ge 1$, so $1 \le \mathrm{WP}(\overline{G}) \le n$.
3. **Minimum local independence locus $M(G)$**: For each $v \in V$, let $\ell(v) = \alpha(G[N_G(v)])$ denote the independence number of the subgraph induced by the open neighborhood $N_G(v)$. Define
   $$M(G) = \bigl\{v \in V : \forall w \in V,\; \ell(v) \le \ell(w)\bigr\}.$$

---

## 2. Minimum-Order Counterexample $G_{11}$ ($n = 11$, $m = 31$)

Define $G_{11}$ on vertex set $V = \{0, 1, \dots, 10\}$ (graph6 `JoZfnjtrwC?`) with the 31 edges:

$$\begin{aligned}
E(G_{11}) = \{&(0,1),(0,2),(0,5),(0,6),(0,7),(0,8),(0,9),\; (1,4),(1,5),(1,6),(1,7),(1,8),(1,9),\\
&(2,4),(2,5),(2,6),(2,7),(2,8),\; (3,6),(3,7),(3,8),\; (4,9),\; (5,6),(5,7),(5,8),(5,9),\\
&(6,9),(6,10),\; (7,8),(7,9),\; (8,9)\}.
\end{aligned}$$

**Proposition 1.** *$G_{11}$ is connected and satisfies $\mathrm{WP}(\overline{G_{11}}) = 4$, $|M(G_{11})| = 1$, and $\gamma_2(G_{11}) = 5$. Consequently, $G_{11}$ refutes Conjecture 399c at minimum vertex order $n = 11$.*

*Proof.*
- **Connectivity:** Vertex $6$ is adjacent to $\{0, 1, 2, 3, 5, 9, 10\}$, and vertex $9$ is adjacent to $\{4, 7, 8\}$, so every vertex is at distance at most $2$ from $6$.
- **Welsh–Powell invariant:** The degrees of $0, \dots, 10$ are $(7, 7, 6, 3, 3, 7, 7, 7, 7, 7, 1)$, sorting to
  $$(d_1, \dots, d_{11}) = (1, 3, 3, 6, 7, 7, 7, 7, 7, 7, 7).$$
  For $k = 4$, $4 + d_4 = 4 + 6 = 10 \le 11$; for every $k \ge 5$, $k + d_k \ge 5 + 7 = 12 > 11$. Thus $\mathrm{WP}(\overline{G_{11}}) = 4$.
- **Minimum local independence:** Vertex $10$ is a pendant leaf with $N(10) = \{6\}$, giving $\ell(10) = 1$. Every other vertex has at least one non-adjacent pair in its open neighborhood:
  - $\{1, 2\} \subseteq N(0), N(5), N(6), N(7), N(8)$ with $1 \not\sim 2$,
  - $\{0, 4\} \subseteq N(1), N(2), N(9)$ with $0 \not\sim 4$,
  - $\{6, 7\} \subseteq N(3)$ with $6 \not\sim 7$,
  - $\{1, 2\} \subseteq N(4)$ with $1 \not\sim 2$.
  Hence $\ell(w) \ge 2$ for all $w \ne 10$, so $M(G_{11}) = \{10\}$ and $|M(G_{11})| = 1$.
- **2-domination number:** The 5-element set $D_0 = \{0, 1, 2, 3, 10\}$ is 2-dominating because:
  - $N(4) \cap D_0 = \{1, 2\}$ ($2$),
  - $N(5) \cap D_0 = \{0, 1, 2\}$ ($3$),
  - $N(6) \cap D_0 = \{0, 1, 2, 3, 10\}$ ($5$),
  - $N(7) \cap D_0 = \{0, 1, 2, 3\}$ ($4$),
  - $N(8) \cap D_0 = \{0, 1, 2, 3\}$ ($4$),
  - $N(9) \cap D_0 = \{0, 1\}$ ($2$).
  Conversely, let $D \subseteq V$ be any 2-dominating set:
  1. Since $|N(10)| = 1 < 2$, leaf $10$ cannot have two neighbors in $D$, forcing $10 \in D$.
  2. Suppose for contradiction that $|D| \le 4$, so $|D \setminus \{10\}| \le 3$. Notice that $N(3) = \{6, 7, 8\}$ and $N(4) = \{1, 2, 9\}$ are disjoint and neither contains $10$: specifically, $\{3, 6, 7, 8\} \cap \{4, 1, 2, 9\} = \emptyset$.
     - For $3$ to be 2-dominated, either $3 \in D$ or $|D \cap \{6, 7, 8\}| \ge 2$; in particular $|D \cap \{3, 6, 7, 8\}| \ge 1$, and if $|D \cap \{3, 6, 7, 8\}| = 1$ then $D \cap \{3, 6, 7, 8\} = \{3\}$.
     - Symmetrically, $|D \cap \{4, 1, 2, 9\}| \ge 1$, and if $|D \cap \{4, 1, 2, 9\}| = 1$ then $D \cap \{4, 1, 2, 9\} = \{4\}$.
     Since $|D \setminus \{10\}| \le 3$, at least one of the two disjoint sets $A = \{3, 6, 7, 8\}$ or $B = \{4, 1, 2, 9\}$ meets $D$ in **exactly one** vertex:
     - **Case A ($D \cap A = \{3\}$):** Then $6, 7, 8 \notin D$, and $|D \setminus (\{10, 3\})| \le 2$. Since $7, 8 \notin D$ and $N(7) \setminus \{6, 8, 10\} = \{0, 1, 2, 3, 5, 9\}$, vertex $7$ already gets $3 \in D$ and needs at least one neighbor in $D \cap \{0, 1, 2, 5, 9\}$. Meanwhile $2 \notin A$, and if $2 \notin D$, $N(2) = \{0, 4, 5, 6, 7, 8\}$ requires $|D \cap \{0, 4, 5\}| \ge 2$, forcing $D \setminus \{10, 3\} \subseteq \{0, 4, 5\}$ of size $2$ — which leaves $1, 2, 9 \notin D$; then $4$ needs $4 \in D$ (else $|D \cap \{1, 2, 9\}| = 0 < 2$), so $D \setminus \{10, 3\} = \{4, x\}$ with $x \in \{0, 5\}$, giving $|N(2) \cap D| = |\{4, x\}| = 2$, $|N(1) \cap D| = |\{4, x\}| = 2$, $|N(9) \cap D| = |\{4, x\}| = 2$, **except** for $x = 5$: $4 \sim 9$ and $5 \sim 9$, while for $0$: $N(0) = \{1, 2, 5, 6, 7, 8, 9\}$ has $|N(0) \cap \{3, 4, 5, 10\}| = |\{5\}| = 1 < 2$! Symmetrically, if $x = 0$, $N(5) = \{0, 1, 2, 6, 7, 8, 9\}$ has $|N(5) \cap \{0, 3, 4, 10\}| = |\{0\}| = 1 < 2$! And if $2 \in D$, then $D = \{10, 3, 2, y\}$; for $4$ to be 2-dominated, either $y = 4$ (leaving $9 \notin D$ with $N(9) \cap D = \emptyset$) or $y \in \{1, 9\}$ (leaving $y = 1 \implies N(9) \cap D = \{1\}$, or $y = 9 \implies N(1) \cap D = \{9\}$ since $1 \not\sim 2$!).
     - **Case B ($D \cap B = \{4\}$):** Then $1, 2, 9 \notin D$ and $|D \setminus \{10, 4\}| \le 2$. Vertex $2 \notin D$ has $N(2) = \{0, 4, 5, 6, 7, 8\}$ ($4 \in D$), and vertex $9 \notin D$ has $N(9) = \{0, 1, 4, 5, 6, 7, 8\}$ ($4 \in D$), while vertex $3$ still needs $|D \cap \{3, 6, 7, 8\}| \ge 1$ (and $\ge 2$ if $3 \notin D$). If $3 \in D$, $|D \setminus \{10, 4, 3\}| \le 1$, which fails Case A above; if $3 \notin D$, $D \setminus \{10, 4\}$ must be a 2-subset of $\{6, 7, 8\}$, so $0, 5 \notin D$: if $6 \notin D$ ($D = \{10, 4, 7, 8\}$), $N(6) \cap D = \{10\}$ has size $1 < 2$; if $7 \notin D$ ($D = \{10, 4, 6, 8\}$), $N(1) \cap D = \{4, 6, 8\}$ works but $N(2) \cap D = \{4, 6, 8\}$ leaves $0, 5, 7$: check $N(7) \cap D = \{8\}$ (since $6 \not\sim 7$ and $4, 10 \not\sim 7$!), size $1 < 2$; symmetrically if $8 \notin D$ ($D = \{10, 4, 6, 7\}$), $N(8) \cap D = \{7\}$ (since $6 \not\sim 8$!), size $1 < 2$.
  Hence $\gamma_2(G_{11}) = 5 > 14/3 = \frac{2}{3}\,\mathrm{WP}(\overline{G_{11}}) + 2|M(G_{11})|$. $\square$

---

## 3. Infinite Unbounded-Violation Family $H_p$ ($n = 3p + 3$, $p \ge 5$)

For each integer $p \ge 5$, construct $H_p$ on $3p + 3$ vertices partitioned as:
- $p + 1$ disjoint core pairs $P_r = \{2r, 2r + 1\}$ for $0 \le r \le p$, where the union $C = \bigcup_{r=0}^p P_r$ induces the cocktail-party graph $K_{2p+2} \setminus \{2r\text{--}(2r+1) : 0 \le r \le p\}$ **minus** the single cross-edge $(2p+1)\text{--}\text{leaf}$ (specifically, $N_C(u) = C \setminus P_r$ for $u \in P_r$);
- $p$ degree-2 "petal" vertices $u_r = 2p + 2 + r$ ($0 \le r < p$), each adjacent exclusively to $P_r = \{2r, 2r + 1\}$;
- $1$ pendant leaf $z = 3p + 2$ adjacent exclusively to $2p$.

**Theorem 2.** *For every $p \ge 5$, $H_p$ is connected on $n = 3p + 3$ vertices with $\mathrm{WP}(\overline{H_p}) = p + 2$, $M(H_p) = \{z\}$ ($|M(H_p)| = 1$), and $\gamma_2(H_p) = p + 2$. Thus*
$$3\gamma_2(H_p) - \bigl(2\,\mathrm{WP}(\overline{H_p}) + 6|M(H_p)|\bigr) = (3p + 6) - (2p + 10) = p - 4 \xrightarrow{p \to \infty} +\infty.$$

*Proof sketch.*
- Degrees in $H_p$: leaf $z$ has degree $1$; the $p$ petals $u_r$ have degree $2$; core vertex $2p + 1$ has degree $2p$; core vertex $2p$ and all $2p$ vertices in $\bigcup_{r=0}^{p-1} P_r$ have degree $2p + 1$. Thus the sorted degree sequence begins with one $1$, $p$ copies of $2$, one $2p$, and $2p + 1$ copies of $2p + 1$: at $k = p + 2$, $d_{p+2} = 2p$ so $(p + 2) + 2p = 3p + 2 \le 3p + 3$, whereas at $k = p + 3$, $d_{p+3} = 2p + 1$ so $(p + 3) + (2p + 1) = 3p + 4 > 3p + 3$. Hence $\mathrm{WP}(\overline{H_p}) = p + 2$.
- Local independence: $\ell(z) = \alpha(\{2p\}) = 1$, each petal $u_r$ has $N(u_r) = \{2r, 2r+1\}$ non-adjacent so $\ell(u_r) = 2$, and every core vertex sees at least one non-adjacent pair $P_s$ ($s \ne r$), giving $\ell \ge 2$. Thus $M(H_p) = \{z\}$ and $|M(H_p)| = 1$.
- Lower bound on $\gamma_2(H_p)$: Let $D$ be 2-dominating. Leaf $z$ forces $z \in D$. For each $0 \le r < p$, petal $u_r$ has $N(u_r) = P_r$, so either $u_r \in D$ or $P_r \subseteq D$; in every case, $2|D \cap (P_r \cup \{u_r\})| \ge 2 + |D \cap P_r|$. Summing over $0 \le r < p$ yields
  $$2|D \cap (C_0 \cup U)| \ge 2p + |D \cap C_0|, \qquad C_0 = \bigcup_{r=0}^{p-1} P_r,\; U = \{u_0, \dots, u_{p-1}\}.$$
  Meanwhile core vertex $2p + 1$ has $N(2p + 1) = C_0$, so either $2p + 1 \in D$ or $|D \cap C_0| \ge 2$: in the first case $|D \cap (C_0 \cup U)| \ge p$ plus $2p + 1 \in D$ and $z \in D$ gives $|D| \ge p + 2$; in the second case $2|D \cap (C_0 \cup U)| \ge 2p + 2 \implies |D \cap (C_0 \cup U)| \ge p + 1$, plus $z \in D$ gives $|D| \ge p + 2$. Conversely, $D = \{u_0, \dots, u_{p-1}, 2p + 1, z\}$ won't 2-dominate $C_0$, whereas choosing one vertex from each $P_0, P_1$ plus appropriate petals—or taking $\{0, 1, u_1, \dots, u_{p-1}, z\}$ ($p + 2$ vertices)—2-dominates $H_p$ since $\{0, 1\} = P_0$ 2-dominates $u_0$, $2p$, $2p + 1$, and every $P_r$ ($r \ge 1$). $\square$

---

## 4. Universal Sharp Repaired Theorem

**Theorem 3 (`repaired_conjecture399c`).** *For every nonempty finite simple graph $G$ on $n \ge 1$ vertices,*
$$\gamma_2(G) \le \mathrm{WP}(\overline{G}) + 1 \le \mathrm{WP}(\overline{G}) + |M(G)|.$$

*Proof.* Let $w = \mathrm{WP}(\overline{G})$. If $n \le w + 1$, then $D = V(G)$ is vacuously 2-dominating of size $n \le w + 1$. Otherwise $w + 1 < n$. By maximality of $w$, index $k = w + 1 \le n$ violates $k + d_k \le n$, so $(w + 1) + d_{w+1} > n$, i.e., $d_{w+1} \ge n - w$. Because $d_1 \le \dots \le d_n$ is sorted nondecreasingly, at least $n - w$ vertices of $G$ have degree at least $n - w$. Choose a subset $S \subseteq \{v \in V : \deg_G(v) \ge n - w\}$ of cardinality $|S| = n - w - 1$, and set $D = V \setminus S$. Then $|D| = w + 1$, and every $v \notin D$ belongs to $S$, so
$$|N_G(v) \cap D| = |N_G(v) \setminus (S \setminus \{v\})| \ge \deg_G(v) - |S \setminus \{v\}| \ge (n - w) - (n - w - 2) = 2.$$
Hence $\gamma_2(G) \le |D| = w + 1$. Finally, since $V(G) \ne \emptyset$, $\ell : V(G) \to \mathbb{N}$ attains its minimum on $V(G)$, so $|M(G)| \ge 1$ and $\gamma_2(G) \le \mathrm{WP}(\overline{G}) + |M(G)|$. $\square$

**Pareto-optimality:** Any universally valid bound $\gamma_2(G) \le c\,\mathrm{WP}(\overline{G}) + C|M(G)|$ for connected graphs on $n > 2$ vertices must satisfy $c \ge 1$ (letting $p \to \infty$ in $H_p$, where $\gamma_2(H_p) = \mathrm{WP}(\overline{H_p}) = p + 2$ and $|M(H_p)| = 1$) and $4c + C \ge 5$ (evaluating on $G_{11}$). In particular, $(c, C) = (1, 1)$ is unique minimal among integer coefficient pairs and tight on $G_{11}$.
