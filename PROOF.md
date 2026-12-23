# Inapproximability Does Not Force Ω(t/ε) Matrix-Vector Products for Relative-Error Spectral Sums

- **Author:** Linh V. H. Le (`Unaffiliated, USA`, ORCID `0009-0009-4743-5806`)
- **Repository:** <https://github.com/linh-math-proofs/derezinski-epperly-meyer-2602-04842-trace-lower-bound>
- **Source problem:** arXiv:2602.04842
- **Zenodo DOI:** <https://doi.org/10.5281/zenodo.25545176>
- **Palomar Registry (Lean-verified):** [PALOMAR-2026-12-23-000089](https://palomar-registry.org/entry?id=PALOMAR-2026-12-23-000089&version=1)
- **Canonical files:** [`RESEARCH_NOTE.pdf`](RESEARCH_NOTE.pdf) · [`RESEARCH_NOTE.tex`](RESEARCH_NOTE.tex) · [`CITATION.cff`](CITATION.cff)

---
## Abstract

Derezi\'nski, Epperly, and Meyer (COLT 2026) asked whether relative-error estimation of the spectral sum $\tr(f(A))$ to accuracy $\eps$ requires $\Omega(t/\eps)$ matrix-vector products whenever $f$ is inapproximable by polynomials of degree $t$. We show that it does not. On a $(t+2)$-point subset of $[0,1]$, a $(t,15/32)$-inapproximable step function admits an estimator using $O(\sqrt t/\eps + t)$ products in every dimension. On the interval $[0,1]$, every function in a cone of operator-monotone functions, including $x/(x+\delta)$ and $\ln(1+x/\delta)$ with $\delta = 1/(16t^2)$, admits an estimator using $O(\sqrt t/\eps + t\ln(1/\eps))$ products, although $x/(x+\delta)$ is inapproximable with $\alpha$ independent of $t$; for $x/(x+\delta)$ and $x + x/(x+\delta)$ the term $t\ln(1/\eps)$ is necessary. Conversely, inapproximability forces $\Omega(t)$ products at constant accuracy, and a continuous ramp comparable to $x$ does force $\Omega(t/\eps)$. The upper bounds handle part of the spectrum with plain products of $A$, so that only a few probes pay the polynomial degree.

## Introduction

Randomized trace estimation is the basic primitive behind stochastic estimates of log-determinants, Schatten norms, and other spectral sums $\tr(f(A))$. For $f(x) = x$ on positive semidefinite matrices, estimating the trace to relative error $\eps$ costs $\Theta(1/\eps)$ matrix-vector products: Meyer, Musco, Musco, and Woodruff~\cite{MMMW21} proved the upper bound with Hutch++, and Meyer~\cite{Mey24} proved the matching lower bound for adaptive algorithms. For a general $f$, polynomial approximation of degree $t$ costs $t$ products per application of $f(A)$. Derezi\'nski, Epperly, and Meyer~\cite[Theorem~2.4 and Theorem~A.1]{DEM26}, refining a framework of Chewi, de Dios Pont, Li, Lu, and Narayanan~\cite{CDLLN24}, proved a converse: if $f$ is inapproximable by degree-$t$ polynomials, then $\Omega(t)$ products are needed for additive error $O(\|f(A)\|_{\mathrm F})$. In the conclusion of their paper~\cite[Section~4]{DEM26} they asked whether these two costs multiply, that is, whether an $\Omega(t/\eps)$ lower bound holds for relative error $\eps$ when $f$ is inapproximable up to degree $t$. We show that inapproximability alone does not force this rate, and we locate where it does hold.

We now fix the model. Let $\cS \subseteq \R$ be bounded and let $f \colon \cS \to \R_{\ge 0}$ with $\sup_{\cS} f > 0$. Following~\cite{DEM26}, $f$ is *$(t,\alpha)$-inapproximable on $\cS$* if every real polynomial $p$ of degree at most $t$ satisfies
\begin{equation}
  \sup_{\lambda \in \cS} |p(\lambda) - f(\lambda)| \;\ge\; \alpha \sup_{\lambda \in \cS} |f(\lambda)|.
\end{equation}
An algorithm accesses an unknown symmetric $A \in \R^{n \times n}$ with spectrum in $\cS$ only through products $v \mapsto Av$, where each query may depend on internal randomness and on all previous responses. For a target accuracy $\eps \in (0, \tfrac12)$ it must output $\widetilde{\tr}$ with
\begin{equation}
  \Pr\bigl[\,|\widetilde{\tr} - \tr(f(A))| \le \eps \tr(f(A))\,\bigr] \;\ge\; \tfrac23
\end{equation}
for every such $A$. We write $Q(f, \cS, \eps, n)$ for the least worst-case number of products used by such an algorithm.

### Results

Our first counterexample uses a finite spectrum. The idea is to place a $0/1$ jump across a gap of width $\delta \asymp t^{-2}$ just to the right of $0$, with the remaining $t+1$ spectral points at the Chebyshev extrema of $[\delta, 1]$. Degree-$t$ polynomials cannot bridge a jump that sits at the Chebyshev scale of the endpoint, and the resulting matrix function $f_t(A)$ is the orthogonal projection onto $\operatorname{range}(A)$, so $\tr(f_t(A)) = \rank A$ is visible to sketches of degree one. Concretely, fix an integer $t \ge 1$ and put $\delta \coloneqq 1/(16t^2)$. Let
\[
  \lambda_i \coloneqq \delta + (1-\delta)\sin^2\!\Bigl(\frac{(i-1)\pi}{2t}\Bigr), \qquad i = 1, \dots, t+1,
\]
so that $\delta = \lambda_1 < \lambda_2 < \dots < \lambda_{t+1} = 1$, and define
\begin{equation}
  \Sd \coloneqq \{0, \lambda_1, \dots, \lambda_{t+1}\} \subset [0,1],
  \qquad
  f_t(x) \coloneqq \mathbf 1_{x \ge \delta}.
\end{equation}

**Theorem.** 
Let $t \ge 1$ be an integer. Then:

  
-  $f_t$ is $(t, \tfrac{15}{32})$-inapproximable on $\Sd$;
  
-  for every $\eps \in (0,\tfrac12)$ and every $n \ge 1$, the two-stage algorithm of Section~(sec:alg) satisfies~(eq:rel) for $f = f_t$ and every symmetric $A \in \R^{n\times n}$ with spectrum in $\Sd$, and its worst-case number of products $Q(t, \eps)$ satisfies
  \begin{equation}
    Q(f_t, \Sd, \eps, n) \;\le\; Q(t,\eps) \;<\; \frac{2\sqrt{6(t+1)}}{\eps} + t + 2 \;\le\; \Bigl(\frac{4\sqrt3}{\sqrt t} + 3\eps\Bigr)\frac{t}{\eps}.
  \end{equation}

Given $c > 0$, taking $\eps = \min(c/6, 1/4)$ and any integer $t > 192/c^2$ in~(eq:cost) gives $Q(f_t, \Sd, \eps, n) < c\,t/\eps$ for all $n \ge 1$, so with $\alpha = 15/32$ no bound of the form $c\,t/\eps$ holds for any threshold dimension. The instance is not degenerate in the obvious ways: $\Sd \subseteq [0,1]$ contains $0$ and $1$, $f_t(0) = 0$ and $f_t(1) = 1$ as for $f(x) = x$, $f_t$ is nondecreasing, and $\alpha$ does not depend on $t$.

The phenomenon persists for smooth functions on the full interval. For $s > 0$ let $f^{(s)}(x) \coloneqq x/(x+s)$, and let $\mathcal{L}_\delta$ be the cone of functions $f(x) = c_\infty x + \int_{[\delta,\infty)} f^{(s)}(x)\, d\nu(s)$ with $c_\infty \ge 0$, a Borel measure $\nu \ge 0$, and $0 < c_\infty + \int d\nu(s)/s < \infty$. Its inapproximable members are $\phi_t(x) \coloneqq x/(x+\delta)$ and the strict-slope function $g_t(x) \coloneqq x + \phi_t(x)$. Other members, such as $x$, the regularized log-determinant $\ln(1 + x/\delta)$, and the fractional powers $(x+\delta)^p - \delta^p$ for $p \in (0,1)$, are covered by the upper bound below but are not claimed to be inapproximable with $\alpha$ independent of $t$.

**Theorem.** 
Let $t \ge 1$ and $\delta = 1/(16t^2)$. On $\cS = [0,1]$ the function $\phi_t$ is $(t, \frac{1}{2\sqrt e})$-inapproximable and $g_t$ is $(t, \frac{8}{33\sqrt e})$-inapproximable \textup{(}Theorem~(thm:minimax-interval)\textup{)}. For every $f \in \mathcal{L}_\delta$, every $\eps \in (0, \tfrac12)$, and every $n \ge 1$, Theorem~(thm:mlmc) gives
\begin{equation}
  Q(f, [0,1], \eps, n) \;<\; 98\,\frac{\sqrt t}{\eps} + 5\, t \ln\frac{20}{\eps} + 6.
\end{equation}

The lower bounds of Section~(sec:lower) complete the picture.

\filbreak

**Theorem.** 
Let $t \ge 1$. The following lower bounds hold.

  
- If $f \ge 0$ is bounded and $(t,\alpha)$-inapproximable on $\cS$, then $Q(f, \cS, \eps, n) \ge \lfloor t/4 \rfloor + 1$ for every $\eps \in (0, \alpha/4)$ and every $n \ge N_0(t,\alpha) = O(t^6 + t/\alpha)$, which extends~\cite[Theorem~A.1]{DEM26} from relative accuracy $\eps \lesssim \alpha/t^3$ to every $\eps < \alpha/4$ \textup{(}Theorem~(thm:omega-t)\textup{)}.
  
- For $n$ large enough, $Q(\phi_t, [0,1], \eps, n) > \frac{1}{11} t \ln \frac1\eps$ when $\eps \le \frac{1}{8\sqrt e}$ and $Q(g_t, [0,1], \eps, n) > \frac{1}{14} t \ln \frac1\eps$ when $\eps \le \frac{2}{33\sqrt e}$, so for these two functions the term $t\ln(1/\eps)$ in~(eq:intro-cone) cannot be removed \textup{(}Corollary~(cor:log)\textup{)}.
  
- The continuous, strictly increasing ramp $r_t(x) = x + \frac12\min\bigl(1, \max(0, 10t(x - \frac12))\bigr)$ satisfies $x \le r_t(x) \le 2x$ on $[0,1]$, is $(t, \frac1{33})$-inapproximable, and has $Q(r_t, [0,1], \eps, n) = \Omega(t/\eps)$ for $\eps \le \frac1{132}$ and $n$ large \textup{(}Theorem~(thm:ramp)\textup{)}.
  
- If $f$ has infinitely many zeros on $\cS$, then $Q(f, \cS, \eps, n) \to \infty$ as $n \to \infty$, so no nondegeneracy hypothesis that allows infinitely many zeros can give a dimension-free rate \textup{(}Theorem~(thm:zero)\textup{)}.

Thus, among inapproximable functions, the conjectured rate $\Omega(t/\eps)$ holds for some and fails for others. It holds for the ramp $r_t$, which is also comparable to $x$ and whose degree-$D$ error decays only like $t/D$ for $D \ge 2t$. It fails for the step $f_t$ on $\Sd$, whose error vanishes at degree $t+1$, and for $\phi_t$ and $g_t$ in $\mathcal{L}_\delta$, whose errors decay geometrically in $D/t$. What governs the rate is the largest degree at which the relative error still exceeds $4\eps$ (Corollary~(cor:log)(a)): it is $t$ for the step, of order $t\ln(1/\eps)$ for $\phi_t$ and $g_t$, and of order $t/\eps$ for the ramp. Inapproximability at the single degree $t$ cannot separate these cases.

### Proof architecture

Section~(sec:finite) proves Theorem~(thm:main)(thm:main:inapprox) with an explicit Chebyshev equioscillation certificate on the $t+2$ points of $\Sd$. Section~(sec:alg) proves Theorem~(thm:main)(thm:main:alg) by decoupling two regimes, as in Figure~(fig:mechanism). Running Hutch++ on $f_t(A) = p_{t+1}(A)$ would cost $t+1$ products per application and $O(t/\eps)$ in total. Instead, a Gaussian sketch $AG$ with $K$ columns, at one product of $A$ per column, recovers $\tr(f_t(A)) = \rank A$ exactly whenever $\rank A < K$, which is the regime where the Hutchinson estimator has large relative variance. Only when $\rank A \ge K$ do we run plain Hutchinson probes on $p_{t+1}(A)$, and then $m \approx 6/(\eps^2 K)$ probes suffice. Balancing $K$ against $m(t+1)$ gives $K \approx \sqrt{6(t+1)}/\eps$. Section~(sec:cone) transfers this balance to $\mathcal{L}_\delta$, following the Hutch++ design of Meyer, Musco, Musco, and Woodruff~\cite{MMMW21}: a two-pass Rayleigh--Ritz sketch deflates the top of the spectrum with $O(k)$ products of $A$, and a multilevel Chebyshev Hutchinson estimator on the residual pays the degree $O(t\ln(1/\eps))$ only on geometrically fewer probes. Section~(sec:lower) reduces adaptive transcripts to Wishart moment data, as in~\cite{BHSW20,CDLLN24,DEM26}, and compares moment-matched spectra.

\begin{figure}[ht]
\centering
\begin{tikzpicture}[font=\small,box/.style={draw,rounded corners,align=center,inner sep=4pt,text width=4.3cm,minimum height=1.55cm}]
\node[box,fill=blue!6] (s1) at (0,0) {**Stage 1**\\ $K \approx \sqrt{6(t+1)}/\eps$ products\\ $Y = AG$, degree $1$ in $A$};
\node[box,fill=green!6] (s2) at (6.6,0) {**Stage 2**\\ $m \approx 6/(\eps^2 K)$ probes\\ $z^\top p_{t+1}(A)\, z$, degree $t+1$};
\draw[-latex,thick] (s1) -- node[above,font=\footnotesize]{$\rank Y = K$} node[below,font=\footnotesize]{trace $\ge K$} (s2);
\node[below=3pt,align=center,font=\footnotesize] at (s1.south) {$\rank Y < K$: output $\rank Y$ (exact)};
\node[below=3pt,align=center,font=\footnotesize] at (s2.south) {relative variance $\le 2/(mK) \le \eps^2/3$};
\end{tikzpicture}
\caption{The two-stage estimator for $f_t$ on $\Sd$. Small traces are read off from a degree-one sketch; only large traces reach the degree-$(t+1)$ Hutchinson probes.}

\end{figure}

### Verification boundary

The following are checked in Lean using only the standard axioms: Theorem~(thm:main)(thm:main:inapprox); the Gaussian rank identity~(eq:rank); the correctness of the two-stage algorithm for every $n$; the cost bound $Q(t,\eps) < 2\sqrt{6(t+1)}/\eps + t + 2$; and, for every $c > 0$, a choice of $(t,\eps)$ with $Q(t,\eps) < c\,t/\eps$, hence the failure of the $\Omega(t/\eps)$ bound at $\alpha = 15/32$. The last inequality in~(eq:cost) is checked only in this instantiated form. The results of Sections~(sec:cone) and~(sec:lower) are proved in the text and are not mechanized.

## Inapproximability on the Chebyshev set

Let $T_d$ be the Chebyshev polynomial of the first kind, so that $T_d(\cos\theta) = \cos(d\theta)$. The affine map $z(x) \coloneqq (1 + \delta - 2x)/(1-\delta)$ sends $[\delta, 1]$ onto $[-1,1]$ with $z(\lambda_i) = \cos((i-1)\pi/t)$. Hence $T_t(z(\lambda_i)) = (-1)^{i-1}$ for $1 \le i \le t+1$, while the node $0$ lies outside the window, at $z_0 \coloneqq z(0) = (1+\delta)/(1-\delta) > 1$.

The natural candidate for a best approximation is therefore a shifted and scaled copy $q^*(x) = 1 - E\, T_t(z(x))$. On $[\delta, 1]$ its error against $f_t = 1$ oscillates with amplitude $E$, and at $0$ its error is $1 - E\,T_t(z_0)$. The two match exactly when $E = E_t \coloneqq 1/(1 + T_t(z_0))$, so the size of $T_t(z_0)$ is the only quantitative input. Writing $\rho_0 \coloneqq z_0 + \sqrt{z_0^2 - 1} = (1+\sqrt\delta)/(1-\sqrt\delta)$, we have $T_t(z_0) = \cosh(t \ln\rho_0)$ and $t\ln\rho_0 = 2t\sqrt\delta + O(t\delta^{3/2})$ for general $\delta \in (0,1)$, so $T_t(z_0)$ stays bounded precisely when $\delta = O(t^{-2})$. This is why we take $\delta = 1/(16t^2)$.

**Lemma.** 
For every integer $t \ge 1$ and $\delta = 1/(16t^2)$, we have $T_t(z_0) = \cosh(t\ln\rho_0)$ with $\rho_0 = (4t+1)/(4t-1)$, and $1 < T_t(z_0) \le \tfrac{17}{15}$.

**Proof.** 
For $z \ge 1$ and $\rho \coloneqq z + \sqrt{z^2-1}$ we have $z = (\rho + \rho^{-1})/2$, and the three-term recurrence gives $T_d(z) = (\rho^d + \rho^{-d})/2$ by induction on $d$. Put $u \coloneqq \sqrt\delta = 1/(4t)$. Since $z_0^2 - 1 = 4\delta/(1-\delta)^2$, we get
\[
  \rho_0 = \frac{(1+u)^2}{1-u^2} = \frac{1+u}{1-u} = \frac{4t+1}{4t-1} > 1,
\]
so $T_t(z_0) = \cosh(t \ln \rho_0) > 1$. Expanding the logarithm,
\[
  t \ln \rho_0 = 2t\sum_{k \ge 0} \frac{u^{2k+1}}{2k+1} = \frac12 + \sum_{k \ge 1} \frac{1}{2(2k+1)(4t)^{2k}},
\]
which is strictly decreasing in $t$. Since $\cosh$ is increasing on $(0,\infty)$, $T_t(z_0)$ is largest at $t = 1$, where $T_1(z_0) = z_0 = (17/16)/(15/16) = 17/15$.

**Proposition.** 
For every integer $t \ge 1$,
\begin{equation}
  \min_{\deg p \le t}\ \max_{x \in \Sd} |p(x) - f_t(x)| \;=\; E_t \;=\; \frac{1}{1 + T_t(z_0)} \;\ge\; \frac{15}{32}.
\end{equation}
In particular, Theorem~(thm:main)(thm:main:inapprox) holds.

**Proof.** 
Order the points of $\Sd$ as $x_0 \coloneqq 0 < x_k \coloneqq \lambda_k$ for $1 \le k \le t+1$, and let $q^*(x) \coloneqq 1 - E_t\, T_t(z(x))$, which has degree $t$. At $x_0$ we have $q^*(0) - f_t(0) = 1 - T_t(z_0)/(1+T_t(z_0)) = E_t$. At $x_k$ with $k \ge 1$ we have $q^*(\lambda_k) - f_t(\lambda_k) = -E_t (-1)^{k-1} = (-1)^k E_t$. So the error of $q^*$ has absolute value $E_t$ at all $t+2$ points, with alternating signs.

Suppose some $p$ of degree at most $t$ had $\max_{\Sd}|p - f_t| < E_t$. Then $h \coloneqq q^* - p$ has degree at most $t$ and satisfies $(-1)^k h(x_k) > 0$ for $0 \le k \le t+1$. By the intermediate value theorem $h$ has a root in each of the $t+1$ disjoint intervals $(x_k, x_{k+1})$, so $h \equiv 0$, which contradicts $h(x_0) > 0$. Hence the minimum in~(eq:Et) equals $E_t$, and Lemma~(lem:cheb) gives $E_t \ge 1/(1 + 17/15) = 15/32$. Since $\max_{\Sd} |f_t| = 1$, this is~(eq:inapprox) with $\alpha = 15/32$.

## The two-stage algorithm

Both stages rest on one standard fact about Gaussian sketches. Let $A \in \R^{n\times n}$ be symmetric of rank $r$ and let $G \in \R^{n\times K}$ have independent $\mathcal N(0,1)$ entries, with $n, K \ge 1$ arbitrary. Writing $A = U \operatorname{diag}(\mu_1, \dots, \mu_r, 0, \dots, 0)U^\top$ with $U$ orthogonal and all $\mu_i \ne 0$, orthogonal invariance shows that $U^\top G$ again has independent $\mathcal N(0,1)$ entries, so $\rank(AG)$ is the rank of the top $r \times K$ block of $U^\top G$. Since a square matrix with independent standard Gaussian entries is almost surely nonsingular, this gives
\begin{equation}
  \rank(AG) = \min(\rank A, K) \quad \text{almost surely},
\end{equation}
including the cases $r = 0$ and $n < K$.

Because $|\Sd| = t+2$, the polynomial
\begin{equation}
  p_{t+1}(x) \coloneqq 1 - \prod_{i=1}^{t+1}\Bigl(1 - \frac{x}{\lambda_i}\Bigr)
\end{equation}
of degree $t+1$ interpolates $f_t$ exactly on $\Sd$. Inapproximability at degree $t$ says nothing about degree $t+1$. For $t \ge 1$ and $\eps \in (0, \tfrac12)$ set the sketch size and the probe count to
\begin{equation}
  K \coloneqq \Bigl\lceil \frac{\sqrt{6(t+1)}}{\eps} \Bigr\rceil,
  \qquad
  m \coloneqq \Bigl\lceil \frac{6}{\eps^2 K} \Bigr\rceil.
\end{equation}
On input a symmetric $A \in \R^{n\times n}$ with spectrum in $\Sd$, the algorithm proceeds as follows.

*Stage~1 ($K$ products).* Draw $G \in \R^{n \times K}$ with independent $\mathcal N(0,1)$ entries, form $Y = AG$, and let $\hat r \coloneqq \rank Y$. If $\hat r < K$, output $\widetilde{\tr} \coloneqq \hat r$.

*Stage~2 ($m(t+1)$ products, run only if $\hat r = K$).* Draw independent $z_1, \dots, z_m \sim \mathcal N(0, I_n)$, also independent of $G$. For each $j$, compute $p_{t+1}(A) z_j$ with $t+1$ products by setting $w_0 \coloneqq z_j$, then $w_i \coloneqq w_{i-1} - \lambda_i^{-1} A w_{i-1}$ for $1 \le i \le t+1$, and finally $p_{t+1}(A) z_j = z_j - w_{t+1}$. Output
\[
  \widetilde{\tr} \coloneqq \frac1m \sum_{j=1}^m z_j^\top p_{t+1}(A) z_j.
\]
This is the Girard--Hutchinson estimator~\cite{Gir89,Hut89} applied to $p_{t+1}(A)$.

**Theorem.** 
Let $t \ge 1$ be an integer, let $\eps \in (0,\tfrac12)$, and let $K$ and $m$ be as in~(eq:params). For every $n \ge 1$ and every symmetric $A \in \R^{n\times n}$ with spectrum in $\Sd$, the two-stage algorithm satisfies~(eq:rel) for $f = f_t$. Its worst-case number of products is $Q(t,\eps) = K + m(t+1)$, which satisfies~(eq:cost).

**Proof.** 
Let $r \coloneqq \rank A$. Since $p_{t+1}(0) = 0$ and $p_{t+1}(\lambda_i) = 1$ for every $i$, the polynomial~(eq:poly) satisfies $p_{t+1}(A) = f_t(A)$, so $P \coloneqq f_t(A)$ is the orthogonal projection onto $\operatorname{range}(A)$ and $\tr(f_t(A)) = r$.

*Small traces.* If $r < K$ (this includes $r = 0$ and every case with $n < K$), the rank identity~(eq:rank) gives $\hat r = r < K$ almost surely. Stage~1 then outputs $r$ exactly.

*Large traces.* If $r \ge K$, the rank identity~(eq:rank) gives $\hat r = K$ almost surely, so Stage~2 runs. Write $P = U \operatorname{diag}(I_r, 0) U^\top$ with $U$ orthogonal. Then $\xi_j \coloneqq U^\top z_j$ are independent $\mathcal N(0, I_n)$ vectors, and
\[
  X_j \coloneqq z_j^\top P z_j = \sum_{i=1}^r \xi_{j,i}^2
\]
are independent $\chi^2_r$ variables with mean $r$ and variance $2r$. Chebyshev's inequality, together with $r \ge K$ and $m \ge 6/(\eps^2 K)$, gives
\[
  \Pr\bigl[\,|\widetilde{\tr} - r| > \eps r\,\bigr] \;\le\; \frac{2r/m}{\eps^2 r^2} \;=\; \frac{2}{m\eps^2 r} \;\le\; \frac{2}{m \eps^2 K} \;\le\; \frac13.
\]
In both cases~(eq:rel) holds.

*Cost.* Using~(eq:params), $\lceil u \rceil < u + 1$, and $K \ge \sqrt{6(t+1)}/\eps$, we get $m < \sqrt6/(\eps\sqrt{t+1}) + 1$. Hence
\[
  K + m(t+1) \;<\; \Bigl(\frac{\sqrt{6(t+1)}}{\eps} + 1\Bigr) + \Bigl(\frac{\sqrt{6(t+1)}}{\eps} + t + 1\Bigr) \;=\; \frac{2\sqrt{6(t+1)}}{\eps} + t + 2.
\]
Finally, $t + 1 \le 2t$ and $t + 2 \le 3t$ for $t \ge 1$, which gives the last inequality in~(eq:cost).

Theorem~(thm:alg) is Theorem~(thm:main)(thm:main:alg), and together with Proposition~(prop:inapprox) it proves Theorem~(thm:main).

## Smooth operator-monotone functions on \texorpdfstring{$[0,1]$
{[0,1]}}

The conjecture also fails on the connected interval $\cS = [0,1]$: $\phi_t$ and $g_t$ are $(t,\alpha)$-inapproximable with $\alpha$ independent of $t$ (Theorem~(thm:minimax-interval)), yet every function in the cone $\mathcal{L}_\delta$ of Section~(sec:intro), these two included, admits a relative-error estimator with $O(\sqrt t/\eps + t\ln(1/\eps))$ products (Theorem~(thm:mlmc)). The other members of $\mathcal{L}_\delta$, such as $x$, $\ln(1+x/\delta)$, and $(x+\delta)^p - \delta^p$, are covered by the same upper bound but are not claimed to be inapproximable with a $t$-independent $\alpha$.

The cone is the natural class for this phenomenon. Each kernel $f^{(s)}(x) = x/(x+s)$ with $s \ge \delta$ has its pole at $-s$, at distance at least $\delta$ from $[0,1]$, so its best degree-$D$ error decays like $\rho_s^{-D} \le \rho^{-D}$ with $\ln\rho \asymp \sqrt\delta \asymp 1/t$. For $s = \delta$ the error is still a constant fraction at degree $t$, which gives inapproximability, but it decays geometrically beyond $t$. Nonnegative mixtures of these kernels plus a linear term inherit the geometric decay in the multiplicative form of Theorem~(thm:cheb-mult), and $\mathcal{L}_\delta$ is exactly the set of such mixtures. Throughout, $t \ge 1$ and $\delta = 1/(16t^2)$ are fixed, and for $s > 0$ we write
\begin{equation}
  a_s \coloneqq 1 + 2s, \qquad \rho_s \coloneqq a_s + \sqrt{a_s^2 - 1} = \bigl(\sqrt{1+s} + \sqrt s\bigr)^2 > 1, \qquad \kappa_s \coloneqq \rho_s^{-1},
\end{equation}
with $a \coloneqq a_\delta$, $\rho \coloneqq \rho_\delta$, and $\kappa \coloneqq \kappa_\delta$. For $f = c_\infty x + \int_{[\delta,\infty)} f^{(s)}\, d\nu(s) \in \mathcal{L}_\delta$ put $L_0(f) \coloneqq c_\infty + \int_{[\delta,\infty)} d\nu(s)/s \in (0,\infty)$. Since $\delta x/((1+\delta)s) \le f^{(s)}(x) \le x/s$ for $x \in [0,1]$ and $s \ge \delta$, every $f \in \mathcal{L}_\delta$ satisfies
\begin{equation}
  f(0) = 0 \qquad\text{and}\qquad \frac{\delta}{1+\delta}\, L_0(f)\, x \;\le\; f(x) \;\le\; L_0(f)\, x \quad (x \in [0,1]).
\end{equation}
So $f$ is strictly increasing with $\max_{[0,1]} f = f(1) > 0$, and for symmetric $A$ with spectrum in $[0,1]$ we have $\tr(f(A)) = 0$ if and only if $A = 0$. The log-determinant $\ln(1 + x/\delta) = \int_\delta^\infty f^{(s)}(x)\, ds/s$ has $c_\infty = 0$ and $d\nu(s) = ds/s$, and $(x+\delta)^p - \delta^p$ for $p \in (0,1)$ has $c_\infty = 0$ and $d\nu(s) = \pi^{-1}\sin(p\pi)(s-\delta)^p s^{-1}\, ds$.

### Exact minimax errors

We need the exact minimax value twice: at degree $d = t$ to certify inapproximability, and at general degree $d$ to feed the $t\ln(1/\eps)$ lower bound of Corollary~(cor:log). For bounded $f$ on $\cS$ write $E_d(f; \cS) \coloneqq \inf_{\deg p \le d} \sup_{\cS} |p - f|$.

**Theorem ({Exact minimax errors of $\phi_t$ and $g_t$ on $[0,1).** $}]
Let $t \ge 1$, $\delta = 1/(16t^2)$, and let $d \ge 1$ be an integer. Then
\begin{equation}
\begin{gathered}
  E_d(\phi_t; [0,1]) = E_d(g_t; [0,1]) = \frac{1}{2(1+\delta)\rho^d},\\
  \frac{E_d(\phi_t;[0,1])}{\max_{[0,1]}\phi_t} = \frac{1}{2\rho^d},
  \qquad
  \frac{E_d(g_t;[0,1])}{\max_{[0,1]} g_t} \ge \frac{8}{33\rho^d}.
\end{gathered}
\end{equation}
Since $\ln\rho < 1/(2t)$, at $d = t$ the function $\phi_t$ is $(t, \frac{1}{2\sqrt e})$-inapproximable and $g_t$ is $(t, \frac{8}{33\sqrt e})$-inapproximable on $[0,1]$.

**Proof.** 
With $u \coloneqq 2x - 1 \in [-1,1]$ we have $x + \delta = (u+a)/2$, so $\phi_t(x) = 1 - 2\delta/(u+a)$, and the affine change of variable preserves polynomial degree. Chebyshev's classical formula (see Achieser~\cite{Ach56}) gives, for $a > 1$,
\[
  E_d\bigl(1/(u+a); [-1,1]\bigr) = \frac{(a - \sqrt{a^2-1})^d}{a^2 - 1} = \frac{\rho^{-d}}{a^2-1}.
\]
Since $a^2 - 1 = 4\delta(1+\delta)$, this yields $E_d(\phi_t; [0,1]) = 2\delta\rho^{-d}/(4\delta(1+\delta)) = 1/(2(1+\delta)\rho^d)$.

Because $g_t - \phi_t = x$ has degree $1 \le d$, the shift $p \mapsto p + x$ gives $E_d(g_t;[0,1]) = E_d(\phi_t;[0,1])$. Dividing by $\phi_t(1) = 1/(1+\delta)$ and $g_t(1) = (2+\delta)/(1+\delta)$, and using $2(2+\delta) \le 33/8$ for $\delta \le 1/16$, gives the relative errors in~(eq:minimax). Finally $\ln\rho = 2\operatorname{arsinh}\sqrt\delta = 2\int_0^{1/(4t)} (1+s^2)^{-1/2}\, ds < 1/(2t)$, so $\rho^t < \sqrt e$.

### Multiplicative Chebyshev approximants

Relative-error estimation needs an approximation whose error is *multiplicative*, $|p_D - f| \le \eta_D f$, rather than uniform. A uniform error $\eta \max f$ would only bound the bias by $\eta\, n \max f$, which is useless when $\tr(f(A))$ is far below $n \max f$. The kernel-wise construction $p_{D,s} = f^{(s)}\bigl(1 - T_D(1-2x)/T_D(1+2s)\bigr)$ achieves a multiplicative error because its remainder carries the factor $f^{(s)}(x)$ itself. Part~(c) below also uses the identity $2T_pT_q = T_{p+q} + T_{|p-q|}$ to read all quadratic forms $z^\top T_k(I - 2A) z$ with $k \le D$ off half as many Chebyshev vectors, which halves the probe cost.

**Theorem (Multiplicative Chebyshev approximants on $\mathcal{L}_\delta$).** 
Let $f = c_\infty x + \int_{[\delta,\infty)} f^{(s)}\, d\nu(s) \in \mathcal{L}_\delta$ and let $D \ge 1$ be an integer. With $a_s$ and $\kappa_s$ from~(eq:as), for $s \ge \delta$ and $0 \le k \le D - 1$ set $c_k^{(D)}(s) \coloneqq (\kappa_s^k - \kappa_s^{2D-k})/(1 + \kappa_s^{2D}) \in (0,1)$ and $\bar\gamma_k^{(D)} \coloneqq \int_{[\delta,\infty)} 2c_k^{(D)}(s)(a_s^2-1)^{-1/2}\, d\nu(s)$, and define
\begin{equation}
  p_D(x) \coloneqq c_\infty x + x\Bigl(\bar\gamma_0^{(D)} + 2\sum_{k=1}^{D-1}\bar\gamma_k^{(D)} T_k(1-2x)\Bigr).
\end{equation}
Then the following hold.

- For $s \ge \delta$ let $p_{D,s}(x) \coloneqq \frac{2x}{\sqrt{a_s^2-1}}\bigl(c_0^{(D)}(s) + 2\sum_{k=1}^{D-1} c_k^{(D)}(s) T_k(1-2x)\bigr)$. Then $p_{D,s} = f^{(s)} - R_{D,s}$ with $R_{D,s}(x) \coloneqq f^{(s)}(x)\, T_D(1-2x)/T_D(1+2s)$, and $p_D = c_\infty x + \int p_{D,s}\, d\nu(s)$ has degree at most $D$, satisfies $p_D(0) = 0$, and obeys $|p_D(x) - f(x)| \le \eta_D f(x)$ on $[0,1]$ with $\eta_D \coloneqq 1/T_D(a) < 2\rho^{-D}$.

- We have $2/(\sqrt{17}\,t) \le \ln\rho < 1/(2t)$.

- For symmetric $A \in \R^{n\times n}$, $z \in \R^n$, and $1 \le D' < D$, both $z^\top p_D(A) z$ and $z^\top(p_D(A) - p_{D'}(A))z$ can be computed with exactly $\lceil D/2\rceil$ products with $A$.

**Proof.** 
*Part (a).* Put $w = 1 - 2x$, so $a_s - w = 2(x+s)$. By induction on $d \ge 1$, $S_d(w) \coloneqq (T_d(a_s) - T_d(w))/(a_s - w)$ satisfies $S_{d+1} = 2a_s S_d - S_{d-1} + 2T_d(w)$ and equals $U_{d-1}(a_s) + 2\sum_{k=1}^{d-1} U_{d-1-k}(a_s) T_k(w)$, where $U_j(a_s) = (\rho_s^{j+1} - \rho_s^{-j-1})/(\rho_s - \rho_s^{-1})$.

Since $(\rho_s - \rho_s^{-1})/2 = \sqrt{a_s^2-1} = 2\sqrt{s(1+s)}$ and $T_D(a_s) = (\rho_s^D + \rho_s^{-D})/2$, we get $2U_{D-1-k}(a_s)/T_D(a_s) = 2c_k^{(D)}(s)/\sqrt{a_s^2-1} < 1/s$. Hence $\bar\gamma_k^{(D)} \le \int d\nu(s)/s < \infty$, and $p_{D,s}(x) = 2xS_D(w)/T_D(a_s) = f^{(s)}(x)(1 - T_D(1-2x)/T_D(a_s))$.

Integrating against $\nu$ and using $T_D(1+2s) \ge T_D(a) > \rho^D/2$ for $s \ge \delta$, $|T_D(1-2x)| \le 1$, and $c_\infty x \ge 0$, we obtain $|p_D(x) - f(x)| \le T_D(a)^{-1}\int f^{(s)}(x)\, d\nu(s) \le \eta_D f(x)$.

*Part (b).* Since $\delta \le 1/16$, $\ln\rho = 2\int_0^{\sqrt\delta}(1+u^2)^{-1/2}\, du$ lies between $2\sqrt\delta/\sqrt{1+\delta} \ge 2/(\sqrt{17}\,t)$ and $2\sqrt\delta = 1/(2t)$.

*Part (c).* Set $\Xi \coloneqq I_n - 2A$ and $M \coloneqq \lceil D/2\rceil$. Compute $v_0 \coloneqq z$, $v_1 \coloneqq z - 2Az$, and $v_{j+1} \coloneqq 2v_j - 4Av_j - v_{j-1}$ for $1 \le j \le M - 1$, so that $v_j = T_j(\Xi)z$ for $0 \le j \le M$ at a cost of $M$ products. By the symmetry of $\Xi$ and $2T_pT_q = T_{p+q} + T_{|p-q|}$, every $\sigma_k \coloneqq z^\top T_k(\Xi) z$ with $0 \le k \le D$ is recovered without further products:
\begin{equation}
  \sigma_{2j} = 2\|v_j\|_2^2 - \|v_0\|_2^2, \qquad \sigma_{2j+1} = 2\langle v_j, v_{j+1}\rangle - \langle v_0, v_1\rangle.
\end{equation}
Substituting $2xT_k(w) = \frac12(2T_k(w) - T_{k+1}(w) - T_{k-1}(w))$ for $k \ge 1$ into~(eq:pD) gives
\[
  z^\top p_D(A)z = \frac{c_\infty + \bar\gamma_0^{(D)}}{2}(\sigma_0 - \sigma_1) + \frac12\sum_{k=1}^{D-1}\bar\gamma_k^{(D)}(2\sigma_k - \sigma_{k+1} - \sigma_{k-1}),
\]
and the same scalars $\sigma_0, \dots, \sigma_D$ from~(eq:halfdeg) give $z^\top p_{D'}(A)z$ for every $D' < D$.

### Rayleigh--Ritz deflation with multilevel Hutchinson

The estimator follows the Hutch++ design of Meyer, Musco, Musco, and Woodruff~\cite{MMMW21}: deflate the top of the spectrum with plain products of $A$, then run Hutchinson probes on the residual. It plays the role that Stage~1 and Stage~2 played in Section~(sec:alg). The Hutchinson variance of $z^\top Mz$ is $2\|M\|_{\mathrm F}^2$, and $\|f(A)\|_{\mathrm F}^2$ can be as large as a constant times $\tr(f(A))$ when the trace sits on a few large eigenvalues; this is the small-trace regime that Stage~1 resolved exactly in the finite case. Here a Rayleigh--Ritz sketch $\hat A$ captures the top $k$ eigendirections, and the residual obeys $\mathbb{E}\|B_j(A) - B_j(\hat A)\|_{\mathrm F}^2 \lesssim \tr(f(A))^2/k$ (Lemma~(lem:rr)(lem:rr:c)).

A bias of $\eps/10$ needs degree $D_L \asymp t\ln(1/\eps)$, but the level differences $B_j$ of a multilevel (telescoping) estimator in the sense of Giles~\cite{Gil08} decay doubly exponentially, so $m_j \propto 4^{-j}$ probes suffice at level $j$. The base degree $D_0$ is chosen so that $\eta_{D_0} < 1/8$, which keeps $B_0$ within a constant factor of $f$, and $D_0 \ge 4t+2$, which is the hypothesis of Lemma~(lem:kernel)(lem:kernel:b). Balancing the sketch cost $\approx 4k$ against $\sum_j m_j D_j/2 \approx D_0/(k\eps^2)$ gives $k \asymp \sqrt{D_0}/\eps$, the counterpart of $K \asymp \sqrt t/\eps$ in Section~(sec:alg).

**Lemma (Two-pass Rayleigh--Ritz sketch).** 
Let $A \in \R^{n\times n}$ be symmetric with spectrum in $[0,1]$ and eigenvalues $\mu_1 \ge \dots \ge \mu_n \ge 0$. Fix an integer $k \ge 1$, set $\ell \coloneqq 2k+1$, and draw $G \in \R^{n\times\ell}$ with independent $\mathcal N(0,1)$ entries. Form $Y \coloneqq AG$ ($\ell$ products), let $s_Y \coloneqq \rank Y$, and let $V_Y \in \R^{n\times s_Y}$ be an orthonormal basis of $\operatorname{range}(Y)$, with $\hat A \coloneqq 0$ if $s_Y = 0$. Otherwise form $AV_Y$ ($s_Y$ products), set $H \coloneqq V_Y^\top A V_Y$ and $P_Y \coloneqq V_Y V_Y^\top$, and let $\hat A \coloneqq V_Y H V_Y^\top = P_Y A P_Y$. The total cost is at most $2\ell = 4k+2$ products, and:

-  $0 \preceq \hat A \preceq I_n$; $\tr(h(\hat A))$ and $z^\top h(\hat A) z$ are computable from $(V_Y, H)$ with no further products for every $h$ with $h(0) = 0$; and $\|h(\hat A)\|_{\mathrm F} \le \|h(A)\|_{\mathrm F}$ for every nondecreasing $h \colon [0,1] \to \R_{\ge 0}$ with $h(0) = 0$;

-  if $\rank A \le \ell$, then $\hat A = A$ almost surely;

-  $\mathbb{E}_G\|A - \hat A\|_{\mathrm F}^2 \le 4\sum_{j > k}\mu_j^2 \le (\tr A)^2/k$, and for every $s > 0$ with $0 < T(s) \coloneqq \tr(f^{(s)}(A)) < \frac38 k$ we also have $\mathbb{E}_G\|A - \hat A\|_{\mathrm F}^2 \le \frac{64}{25}\, s^2T(s)^2/k$.

**Proof.** 
*Part (a).* For a unit vector $u$, $u^\top\hat A u = (P_Yu)^\top A(P_Yu) \in [0, \|P_Yu\|_2^2] \subseteq [0,1]$. Diagonalizing $H = \Phi\operatorname{diag}(\hat\mu_1, \dots, \hat\mu_{s_Y})\Phi^\top$ gives $h(\hat A) = (V_Y\Phi)\operatorname{diag}(h(\hat\mu_i))(V_Y\Phi)^\top$ whenever $h(0) = 0$. Since $H$ is a compression of $A$, the Cauchy interlacing (Poincar\'e separation) theorem gives $\hat\mu_i \le \mu_i$ for $1 \le i \le s_Y$, hence $\|h(\hat A)\|_{\mathrm F} \le \|h(A)\|_{\mathrm F}$.

*Part (b).* By the rank identity~(eq:rank), $\rank(AG) = \rank A$ almost surely, so $\operatorname{range}(V_Y) = \operatorname{range}(A)$ and $\hat A = P_YAP_Y = A$.

*Part (c), first bound.* If $\rank A \le \ell$, part~(b) gives zero, so assume $\rank A > \ell$; then $n > \ell > k$. Since $(I - P_Y)P_Y = 0$ and $A$ is symmetric,
\[
  \|A - \hat A\|_{\mathrm F}^2 = \|(I - P_Y)A\|_{\mathrm F}^2 + \|P_YA(I - P_Y)\|_{\mathrm F}^2 \le 2\|(I - P_Y)A\|_{\mathrm F}^2.
\]
By Halko, Martinsson, and Tropp~\cite[Theorem~9.1 and Proposition~10.1; see the proof of Theorem~10.5]{HMT11}, with target rank $k$ and oversampling $p = \ell - k = k+1$, we have $\mathbb{E}\|(I - P_Y)A\|_{\mathrm F}^2 \le (1 + k/(p-1))\sum_{j>k}\mu_j^2 = 2\sum_{j>k}\mu_j^2$. With $S_1 \coloneqq \sum_{j\le k}\mu_j$ and $S_2 \coloneqq \sum_{j>k}\mu_j$, the bounds $\mu_{k+1} \le S_1/k$ and $4S_1S_2 \le (\tr A)^2$ give $4\sum_{j>k}\mu_j^2 \le 4\mu_{k+1}S_2 \le (\tr A)^2/k$.

*Part (c), second bound.* Split $T(s) = T_1(s) + T_2(s)$ over $j \le k$ and $j > k$. Monotonicity of $f^{(s)}$ gives $f^{(s)}(\mu_{k+1}) \le T_1(s)/k < \frac38$, so $1 - f^{(s)}(\mu_j) > \frac58$ for all $j > k$. Using $\mu = s f^{(s)}(\mu)/(1 - f^{(s)}(\mu))$, we get $\mu_{k+1} \le \frac85 sT_1(s)/k$ and $\sum_{j>k}\mu_j \le \frac85 sT_2(s)$. Since $4T_1(s)T_2(s) \le T(s)^2$, this yields $4\sum_{j>k}\mu_j^2 \le 4\mu_{k+1}\sum_{j>k}\mu_j \le \frac{64}{25}s^2T(s)^2/k$.

**Lemma (Frobenius Lipschitz and kernel-derivative bounds).** 
Let $t \ge 1$ and $\delta = 1/(16t^2)$. Then the following hold.

-  For every $C^1$ function $h \colon [0,1] \to \R$ and symmetric $A, \hat A$ with spectra in $[0,1]$, $\|h(A) - h(\hat A)\|_{\mathrm F} \le \max_{[0,1]}|h'| \cdot \|A - \hat A\|_{\mathrm F}$.

-  For every integer $d \ge 4t+2$ and every real $s \ge \delta$, the remainder $R_{d,s}$ of Theorem~(thm:cheb-mult)(a) satisfies
\begin{equation}
  \max_{x \in [0,1]} s\,|R_{d,s}'(x)| < \frac{2}{\rho^d}\Bigl(\frac18 + \frac{d^2}{8t^2}\Bigr).
\end{equation}

**Proof.** 
*Part (a).* Diagonalize $A = U\operatorname{diag}(\mu)U^\top$ and $\hat A = V\operatorname{diag}(\hat\mu)V^\top$. Then $(U^\top(h(A) - h(\hat A))V)_{ij} = (h(\mu_i) - h(\hat\mu_j))(U^\top V)_{ij}$, and the mean value theorem bounds $|h(\mu_i) - h(\hat\mu_j)|$ by $\max|h'|\cdot|\mu_i - \hat\mu_j|$; summing squares proves the claim.

*Part (b), derivative bounds.* Write $1 - 2x = \cos\theta$ with $\theta \in (0,\pi)$. Then $|T_d'(1-2x)| = d|\sin d\theta|/\sin\theta \le \min(d^2, d/(2\sqrt{x(1-x)}))$, extended to $x \in \{0,1\}$ by continuity.

*Part (b), monotonicity in $s$.* We have $\frac{d}{ds}\ln\rho_s = (s(1+s))^{-1/2}$, and for $d \ge 4t+2$ and $s \ge \delta$, $d^2 s - (1+s) \ge ((4t+2)^2 - 1)/(16t^2) - 1 > 0$. Hence $\frac{\partial}{\partial s}\ln(s\rho_s^{-d}) = (\sqrt{1+s} - d\sqrt s)/(s\sqrt{1+s}) < 0$, so $s\rho_s^{-d}$, $\sqrt s\rho_s^{-d}$, and $\rho_s^{-d}$ are nonincreasing on $[\delta,\infty)$ and largest at $s = \delta$, where $\sqrt\delta = 1/(4t)$.

*Part (b), the two halves of $[0,1]$.* Use $T_d(1+2s) > \rho_s^d/2$, $0 \le f^{(s)} \le 1$, and $(f^{(s)})' = s/(x+s)^2$. On $[0,\frac12]$, the bounds $s^2/(x+s)^2 \le 1$, $\sqrt{1-x} \ge 1/\sqrt2$, and $x + s \ge 2\sqrt{sx}$ give $s|R_{d,s}'(x)| < 2\rho_s^{-d}(1 + d\sqrt s/\sqrt2) \le 2\rho^{-d}(1 + d/(4\sqrt2\,t))$. On $[\frac12, 1]$, $x + s \ge \max(\frac12, s)$ gives $s^2/(x+s)^2 \le 2s$, so $s|R_{d,s}'(x)| < 2s\rho_s^{-d}(2 + 2d^2) \le 4\delta(1+d^2)\rho^{-d} \le 2\rho^{-d}(\frac18 + \frac{d^2}{8t^2})$. For $u \coloneqq d/t > 4$ we have $\frac18 + \frac{u^2}{8} - 1 - \frac{u}{4\sqrt2} > 0$, so the first bound is also dominated by~(eq:kernel).

**Theorem (Relative-error estimation on $\mathcal{L}_\delta$).** 
Let $t \ge 1$, $\delta = 1/(16t^2)$, $f \in \mathcal{L}_\delta$, and $\eps \in (0,\frac12)$. With $p_D$ from~(eq:pD), take the degrees and levels
\[
  D_0 \coloneqq 2\Bigl\lceil\frac{\ln 16}{2\ln\rho}\Bigr\rceil, \qquad L \coloneqq \Bigl\lceil\log_2\frac{\ln(20/\eps)}{\ln 16}\Bigr\rceil \ge 1, \qquad D_j \coloneqq 2^jD_0 \quad (0 \le j \le L),
\]
the level operators $B_0 \coloneqq p_{D_0}$ and $B_j \coloneqq p_{D_j} - p_{D_{j-1}}$ for $1 \le j \le L$, and the sketch size and sample sizes
\[
  k \coloneqq \Bigl\lceil\frac{5\sqrt{D_0}}{\eps}\Bigr\rceil, \qquad m_j \coloneqq \Bigl\lceil\frac{100\cdot 4^{-j}}{k\eps^2}\Bigr\rceil \quad (0 \le j \le L).
\]
Compute $\hat A$ from Lemma~(lem:rr) with this $k$, draw independent $z_{j,i} \sim \mathcal N(0, I_n)$ for $1 \le i \le m_j$, also independent of $G$, evaluate each $z_{j,i}^\top B_j(A)z_{j,i}$ with $D_j/2$ products by Theorem~(thm:cheb-mult)(c) and each $z_{j,i}^\top B_j(\hat A)z_{j,i}$ with none, and output
\begin{equation}
  \widetilde{\tr} \coloneqq \tr\bigl(p_{D_L}(\hat A)\bigr) + \sum_{j=0}^L\frac{1}{m_j}\sum_{i=1}^{m_j} z_{j,i}^\top\bigl(B_j(A) - B_j(\hat A)\bigr)z_{j,i}.
\end{equation}
Then for every $n \ge 1$ and every symmetric $A \in \R^{n\times n}$ with spectrum in $[0,1]$, $\widetilde{\tr}$ satisfies~(eq:rel), and the number of products is
\begin{equation}
  Q_{\mathrm{ML}} \le 2\ell + \sum_{j=0}^L m_j\frac{D_j}{2} < \frac{40\sqrt{D_0}}{\eps} + D_L + 6 < 98\,\frac{\sqrt t}{\eps} + 5\,t\ln\frac{20}{\eps} + 6.
\end{equation}

**Proof.** 
*Trivial case and parameters.* If $T \coloneqq \tr(f(A)) = 0$, then $A = 0$ by~(eq:sandwich), so $\hat A = 0$ and $\widetilde{\tr} = 0$. Assume $T > 0$. By Theorem~(thm:cheb-mult)(b), $2t < 4t\ln2 < \ln 16/(2\ln\rho) \le \sqrt{17}\ln2\cdot t < 3t$, since $17(\ln 2)^2 < 9$. So $D_0$ is even with $4t+2 \le D_0 \le 6t$. Since $20/\eps > 16$, we have $L \ge 1$. Moreover $\rho^{D_j} \ge 16^{2^j}$ gives $\eta_{D_j} < 2\cdot16^{-2^j}$, in particular $\eta_{D_0} < \frac18$ and $\eta_{D_L} < \eps/10$, and $D_L < 2\frac{\ln(20/\eps)}{\ln 16}\cdot 6t < 5t\ln\frac{20}{\eps}$.

*Kernel-wise level bounds.* For $s \ge \delta$ put $B_{0,s} \coloneqq p_{D_0,s} = f^{(s)} - R_{D_0,s}$, $B_{j,s} \coloneqq R_{D_{j-1},s} - R_{D_j,s}$ for $j \ge 1$, and $M_{j,s} \coloneqq B_{j,s}(A) - B_{j,s}(\hat A)$. By~(eq:kernel), $s|B_{0,s}'| \le s^2/(x+s)^2 + s|R_{D_0,s}'| < 1 + \frac18(\frac18 + \frac{36}{8}) = \frac{101}{64}$, and for $j \ge 1$
\[
  s|B_{j,s}'(x)| < 2\cdot16^{-2^{j-1}}\Bigl[\Bigl(\frac18 + \frac98 4^j\Bigr) + \frac1{16}\Bigl(\frac18 + \frac92 4^j\Bigr)\Bigr] = 16^{-2^{j-1}}\Bigl(\frac{17}{64} + \frac{45}{16}\,4^j\Bigr) < \frac{29}{10}\,4^j\cdot16^{-2^{j-1}},
\]
where the last inequality holds since $4^j \ge 4$ implies $\frac{17}{64} \le \frac{17}{256}\,4^j$ and $\frac{17}{256} + \frac{45}{16} = \frac{737}{256} < \frac{29}{10}$.

*Residual bounds per kernel.* Set $U_0 \coloneqq \frac{27}{4}$ and $U_j \coloneqq \frac{13456}{625}\,16^j\cdot256^{-2^{j-1}}$ for $j \ge 1$, and $T(s) \coloneqq \tr(f^{(s)}(A))$. We claim $\mathbb{E}_G\|M_{j,s}\|_{\mathrm F}^2 \le U_jT(s)^2/k$ for every $s \ge \delta$.

If $T(s) \ge \frac38 k$, Lemma~(lem:rr)(lem:rr:a) gives $\|f^{(s)}(\hat A)\|_{\mathrm F}^2 \le \|f^{(s)}(A)\|_{\mathrm F}^2 \le T(s) \le \frac{8}{3k}T(s)^2$. Since $0 \le (1 - \eta_{D_0})f^{(s)} \le B_{0,s} \le (1 + \eta_{D_0})f^{(s)}$, we have $\tr(B_{0,s}(A)B_{0,s}(\hat A)) \ge 0$ and so $\|M_{0,s}\|_{\mathrm F}^2 \le 2(1+\eta_{D_0})^2\|f^{(s)}(A)\|_{\mathrm F}^2 < U_0T(s)^2/k$. For $j \ge 1$, $|B_{j,s}| < \frac{17}{8}16^{-2^{j-1}}f^{(s)}$ gives $\|M_{j,s}\|_{\mathrm F}^2 < \frac{289}{6}256^{-2^{j-1}}T(s)^2/k < U_jT(s)^2/k$ (as $\frac{289}{6} < 16\cdot\frac{13456}{625}$).

If $0 < T(s) < \frac38 k$, Lemma~(lem:rr)(lem:rr:c) and Lemma~(lem:kernel)(lem:kernel:a) give $\mathbb{E}_G\|M_{0,s}\|_{\mathrm F}^2 < (\frac{101}{64})^2\frac{64}{25}T(s)^2/k < U_0T(s)^2/k$ and $\mathbb{E}_G\|M_{j,s}\|_{\mathrm F}^2 < (\frac{29}{10})^2 16^j256^{-2^{j-1}}\frac{64}{25}T(s)^2/k = U_jT(s)^2/k$.

*Integrating over the cone.* Extend $\nu$ to $\tilde\nu$ on $\{\infty\}\sqcup[\delta,\infty)$ with $\tilde\nu(\{\infty\}) \coloneqq c_\infty$, and set $M_{0,\infty} \coloneqq A - \hat A$, $M_{j,\infty} \coloneqq 0$ for $j \ge 1$, and $T(\infty) \coloneqq \tr A$; Lemma~(lem:rr)(lem:rr:c) gives the same bound for $\omega = \infty$. Then $B_j(A) - B_j(\hat A) = \int M_{j,\omega}\, d\tilde\nu(\omega)$ and $T = \int T(\omega)\, d\tilde\nu(\omega)$ (with deterministic integrability since $\|M_{j,s}\|_{\mathrm F} \le C_j s^{-1}\|A\|_{\mathrm F}$), and Fubini and Cauchy--Schwarz give
\begin{equation}
  \mathbb{E}_G\|B_j(A) - B_j(\hat A)\|_{\mathrm F}^2 \le \Bigl(\int\bigl(\mathbb{E}_G\|M_{j,\omega}\|_{\mathrm F}^2\bigr)^{1/2}d\tilde\nu(\omega)\Bigr)^2 \le U_j\frac{T^2}{k}.
\end{equation}

*Bias and variance.* Since $\sum_j B_j = p_{D_L}$ telescopes, the estimator~(eq:mlmc) has $\mathbb{E}[\widetilde{\tr} \mid G] = \tr(p_{D_L}(A))$, whose bias is at most $\eta_{D_L}T < \frac{\eps}{10}T$ by Theorem~(thm:cheb-mult)(a). For symmetric $M$ and $z \sim \mathcal N(0, I_n)$, $\operatorname{Var}(z^\top Mz) = 2\|M\|_{\mathrm F}^2$. Using~(eq:level-var), the law of total variance, and $\sum_{j\ge0}4^jU_j < \frac{27}{4} + \frac{3364}{625} + \frac{841}{625} + 0.002 = 13.48$, we get
\begin{equation}
  \operatorname{Var}(\widetilde{\tr}) = \sum_{j=0}^L\frac{2}{m_j}\mathbb{E}_G\|B_j(A) - B_j(\hat A)\|_{\mathrm F}^2 < \frac{2\cdot13.48}{100}\eps^2T^2 < \frac13\Bigl(\frac{9}{10}\eps T\Bigr)^2.
\end{equation}
Chebyshev's inequality with~(eq:var-chain) at threshold $\frac{9}{10}\eps T$ then gives $\Pr[|\widetilde{\tr} - T| > \eps T] < \frac13$.

*Cost.* Using $\lceil u\rceil < u+1$, $k \ge 5\sqrt{D_0}/\eps$, $\sum_j 2^{-j} < 2$, and $\sum_{j\le L}2^{j-1}D_0 < D_L$, we obtain $Q_{\mathrm{ML}} < (20\sqrt{D_0}/\eps + 6) + 100D_0/(k\eps^2) + D_L \le 40\sqrt{D_0}/\eps + D_L + 6$, and $D_0 \le 6t$ with $40\sqrt6 < 98$ gives~(eq:mlmc-cost).

## Lower bounds and the complexity phase diagram

All lower bounds rest on a two-point principle. Suppose a randomized algorithm satisfies~(eq:rel) and two random matrices $A, \tilde A$ have traces $\tr(f(A))$, $\tr(f(\tilde A))$ whose $\eps$-acceptance intervals are almost surely disjoint. Averaging the success probabilities over the internal seed and applying Fubini's theorem fixes a deterministic adaptive algorithm whose transcripts $\mathcal T, \tilde{\mathcal T}$ on $A$ and $\tilde A$ satisfy
\begin{equation}
  \operatorname{TV}(\mathcal T, \tilde{\mathcal T}) \;\ge\; \tfrac23 - \tfrac13 \;=\; \tfrac13.
\end{equation}
In particular at least one product is always needed, since empty transcripts have total variation $0$.

We take $A = U\Lambda U^\top$ and $\tilde A = U\tilde\Lambda U^\top$ for fixed diagonal $\Lambda, \tilde\Lambda$ and a common Haar-random orthogonal $U$. Rotation invariance makes the transcript a function of Gaussian bilinear moments $g^\top\Lambda^q g'$ alone, so every lower bound reduces to comparing two spectra whose low-order moments, which are mixtures of Wishart matrices, nearly agree. This reduction is the technique of Braverman, Hazan, Simchowitz, and Woodworth~\cite{BHSW20} and of Chewi, de Dios Pont, Li, Lu, and Narayanan~\cite[Lemma~5.8]{CDLLN24}, in the form used by Derezi\'nski, Epperly, and Meyer~\cite[Appendix~A]{DEM26}. For a diagonal $\Lambda$ and integers $b, d$ let
\[
  \operatorname{BilinearPower}(\Lambda; b, d) \coloneqq \bigl(g_i^\top\Lambda^q g_{i'} : 1 \le i, i' \le b,\ 0 \le q \le d\bigr),
\]
where $g_1, \dots, g_b \sim \mathcal N(0, I_n)$ are independent.

**Lemma (Reduction to bilinear powers {\cite[Appendix~A).** {DEM26}}]
Let $\Lambda, \tilde\Lambda \in \R^{n\times n}$ be diagonal, let $U$ be Haar-distributed on $O(n)$, and let $\ell \ge 1$ with $\ell^2 < n$. For every deterministic adaptive algorithm making $\ell$ products, the transcripts on $A = U\Lambda U^\top$ and $\tilde A = U\tilde\Lambda U^\top$ satisfy
\begin{equation}
  \operatorname{TV}(\mathcal T, \tilde{\mathcal T}) \le \operatorname{TV}\bigl(\operatorname{BilinearPower}(\Lambda; \ell+1, 2\ell), \operatorname{BilinearPower}(\tilde\Lambda; \ell+1, 2\ell)\bigr).
\end{equation}
Moreover, if $\Lambda = \operatorname{diag}(\lambda_1^{[N_1]}, \dots, \lambda_J^{[N_J]})$, where $\lambda_j^{[N_j]}$ denotes $N_j$ copies of $\lambda_j$, then $\operatorname{BilinearPower}(\Lambda; b, d)$ has the law of $\bigl(\sum_{j=1}^J\lambda_j^qW^{(j)}\bigr)_{q=0}^d$ for independent $W^{(j)} \sim \operatorname{Wishart}(b, N_j)$, the law of $G^\top G$ for $G \in \R^{N_j\times b}$ with independent $\mathcal N(0,1)$ entries.

### \texorpdfstring{The $\Omega(t)$ bound and optimality of $t\ln(1/\eps)$
{The Omega(t) bound and optimality of t ln(1/epsilon)}}

The plan for the $\Omega(t)$ bound is as follows. The Lagrange dual weights of Lemma~(lem:kl-lagrange)(c)--(d) split into two nonnegative spectra on $t+2$ points with identical moments of order at most $t$ but traces of $f$ differing by about $\alpha nM$. With $\ell$ products, the Gaussianized transcript sees only means (moments of degree at most $2\ell$) and covariances (moments of degree at most $4\ell$), so $\ell = \lfloor t/4\rfloor$ products cannot tell the spectra apart. Lemma~(lem:wishart-goe) supplies the Gaussianization, and Lemma~(lem:kl-lagrange) supplies the finite extraction without continuity, the rounding to integer multiplicities, and the KL control.

The comparison between a Wishart matrix and a shifted GOE matrix below is a self-contained KL variant of the total-variation bound of Meyer~\cite[Theorem~1.2]{Mey26}, which~\cite{DEM26} imports for the same purpose.

**Lemma (Wishart versus GOE).** 
Let $b \ge 1$ and $N \ge 2b$ be integers, let $W \sim \operatorname{Wishart}(b, N)$, and let $Y \coloneqq NI_b + \sqrt N\,G$ with $G$ a GOE matrix, that is, $G$ symmetric with independent entries $G_{ii} \sim \mathcal N(0,2)$ and $G_{ii'} \sim \mathcal N(0,1)$ for $i < i'$. Then
\begin{equation}
  \mathrm{KL}(W \,\|\, Y) \le \frac{b^3 + 3b^2 + 8b}{12(N - b + 1)} \le \frac{2b^3}{N}
  \qquad\text{and}\qquad
  \operatorname{TV}(W, Y) \le \frac{b^{3/2}}{\sqrt N}.
\end{equation}

**Proof.** 
On positive definite $b\times b$ matrices, with Lebesgue measure on the upper triangle, the two densities are
\begin{gather*}
  p_W(X) = 2^{-Nb/2}\Gamma_b(N/2)^{-1}(\det X)^{(N-b-1)/2}e^{-\frac12\tr X}, \\
  p_Y(X) = 2^{-b/2}(2\pi N)^{-b(b+1)/4}\exp\bigl(-\tfrac{1}{4N}\tr((X - NI_b)^2)\bigr).
\end{gather*}
We use $\mathbb{E}\tr W = Nb$, $\mathbb{E}\tr((W - NI_b)^2) = b(b+1)N$, Bartlett's identity $\mathbb{E}\ln\det W = b\ln 2 + \sum_{i=1}^b\psi(\frac{N-i+1}{2})$, and Binet's inequalities $-\ln\Gamma(x) < -(x - \frac12)\ln x + x - \frac12\ln(2\pi)$ and $\psi(x) < \ln x - \frac{1}{2x}$ for $x > 0$.

With these, all terms in $\ln 2$, $\ln\pi$, and $\ln N$ cancel in $\mathbb{E}_W\ln(p_W/p_Y)$, and $-\ln(1 - \frac{i-1}{N}) \le \frac{i-1}{N-i+1}$ gives
\[
  \mathrm{KL}(W\,\|\,Y) \le \frac12\sum_{i=1}^b\frac{(b+1-i)(i-1) + (b+2-i)}{N-i+1} \le \frac{b^3 + 3b^2 + 8b}{12(N-b+1)} \le \frac{2b^3}{N}.
\]
Pinsker's inequality then gives the total-variation bound in~(eq:wishart-goe).

**Lemma (Gaussian KL, rounding, and the Lagrange minimax formula).** 
The following hold.

- For $\mu_1, \mu_2 \in \R^d$ and positive definite $\Sigma_1, \Sigma_2$, if $E \coloneqq \Sigma_2^{-1/2}(\Sigma_1 - \Sigma_2)\Sigma_2^{-1/2}$ has $\|E\|_{\mathrm{op}} \le \frac12$, then $\mathrm{KL}(\mathcal N(\mu_1, \Sigma_1)\,\|\,\mathcal N(\mu_2, \Sigma_2)) \le \frac12\|E\|_{\mathrm F}^2 + \frac12(\mu_1 - \mu_2)^\top\Sigma_2^{-1}(\mu_1 - \mu_2)$.

- Every $y \in \R_{\ge0}^J$ with $\sum_j y_j = n \in \mathbb{Z}_{\ge 0}$ rounds to $N \in \mathbb{Z}_{\ge0}^J$ with $\sum_j N_j = n$ and $|N_j - y_j| < 1$ for all $j$. If moreover $V \in \R^{J\times d}$ has full column rank and $y_j \ge y_{\min} \ge 2$ for all $j$, then $H_y \coloneqq V^\top\operatorname{diag}(y)V$, $H_N \coloneqq V^\top\operatorname{diag}(N)V$, $\mu_y \coloneqq V^\top y$, and $\mu_N \coloneqq V^\top N$ satisfy $\|H_y^{-1/2}(H_N - H_y)H_y^{-1/2}\|_{\mathrm{op}} \le 1/y_{\min}$ and $(\mu_N - \mu_y)^\top H_y^{-1}(\mu_N - \mu_y) \le J/y_{\min}$.

- For $\lambda_1 < \dots < \lambda_{t+2}$ and $f_1, \dots, f_{t+2} \in \R$, the weights $w_j \coloneqq \prod_{i\ne j}(\lambda_j - \lambda_i)^{-1}$ satisfy $\sum_j w_jp(\lambda_j) = [x^{t+1}]p$ for $\deg p \le t+1$, and
\begin{equation}
  E^* \coloneqq \min_{\deg p \le t}\max_j|p(\lambda_j) - f_j| = \frac{|\sum_j w_jf_j|}{\sum_j|w_j|}.
\end{equation}

- If $\cS \subseteq \R$, $t \ge 1$, $\alpha \in (0,1)$, and $f \colon \cS \to \R$ is bounded with $M \coloneqq \sup_{\cS}|f| \in (0,\infty)$ and $E_t(f;\cS) \ge \alpha M$, then there are $\lambda_1 < \dots < \lambda_{t+2}$ in $\cS$ whose $E^*$ in~(eq:lagrange) exceeds $\frac34\alpha M$.

**Proof.** 
*Part (a).* Since $x - \ln(1+x) \le x^2$ for $x \ge -\frac12$, we have $\tr E - \ln\det(I + E) \le \|E\|_{\mathrm F}^2$ in the Gaussian KL formula.

*Part (b).* Round up $n - \sum_j\lfloor y_j\rfloor$ of the coordinates with positive fractional part and round down the rest. Then $-y_{\min}^{-1}\operatorname{diag}(y) \preceq \operatorname{diag}(N - y) \preceq y_{\min}^{-1}\operatorname{diag}(y)$ gives the operator bound. With $B \coloneqq \operatorname{diag}(y)^{1/2}V$ and $\xi \coloneqq \operatorname{diag}(y)^{-1/2}(N - y)$, the quadratic form equals $\xi^\top B(B^\top B)^{-1}B^\top\xi \le \|\xi\|_2^2 \le J/y_{\min}$.

*Part (c).* The Lagrange basis polynomial $L_j$ has leading coefficient $w_j$, so equating coefficients of $x^{t+1}$ in $p = \sum_jp(\lambda_j)L_j$ gives the first identity; in particular $\sum_jw_jp(\lambda_j) = 0$ when $\deg p \le t$. Hence $|\sum_jw_jf_j| = |\sum_jw_j(f_j - p(\lambda_j))| \le \sum_j|w_j|\max_j|p(\lambda_j) - f_j|$. Conversely, with $E_0$ the right side of~(eq:lagrange) and $\sigma$ the sign of $\sum_jw_jf_j$, the interpolant of $f_j - \sigma\operatorname{sgn}(w_j)E_0$ has vanishing $x^{t+1}$-coefficient, so it has degree at most $t$ and error exactly $E_0$.

*Part (d).* In coefficient space $\R^{t+1}$ the closed convex slabs $K(\lambda) \coloneqq \{c : |p_c(\lambda) - f(\lambda)| \le \frac34\alpha M\}$ have empty intersection over $\lambda \in \cS$. For $t+1$ distinct points $\mu_0, \dots, \mu_t \in \cS$ (which exist, since otherwise interpolation gives $E_t(f;\cS) = 0$), the set $K_0 \coloneqq \bigcap_i K(\mu_i)$ is compact by Vandermonde invertibility, so some finite $F \subseteq \cS$ has $K_0 \cap \bigcap_{\lambda\in F}K(\lambda) = \emptyset$. Helly's theorem in $\R^{t+1}$~\cite{Hel23} then yields $t+2$ points $\lambda_1 < \dots < \lambda_{t+2}$ of $\{\mu_i\} \cup F$ with $\bigcap_jK(\lambda_j) = \emptyset$, that is, $E^* > \frac34\alpha M$.

**Theorem (Constant-relative-error $\Omega(t)$ lower bound).** 
Let $\cS \subseteq \R$ be nonempty, $t \ge 1$, $\alpha \in (0,1)$, and let $f \colon \cS \to \R_{\ge0}$ be bounded with $M \coloneqq \sup_{\cS}f \in (0,\infty)$ and $E_t(f;\cS) \ge \alpha M$. Set
\begin{equation}
  N_0(t,\alpha) \coloneqq \max\Bigl(2304(t+2)^3(\lfloor t/4\rfloor + 1)^3,\ \Bigl\lceil\frac{8(t+2)}{\alpha}\Bigr\rceil\Bigr).
\end{equation}
Then $Q(f, \cS, \eps, n) \ge \lfloor t/4\rfloor + 1$ for every $\eps \in (0, \alpha/4)$ and every $n \ge N_0(t,\alpha)$.

**Proof.** 
*Two moment-matched spectra.* Let $J \coloneqq t+2$ and pick $\lambda_1 < \dots < \lambda_J$ by Lemma~(lem:kl-lagrange)(d), so that $E^* > \frac34\alpha M$. Let $\sigma$ be the sign of $\sum_jw_jf(\lambda_j)$, put $\hat w_j \coloneqq \sigma w_j/\sum_i|w_i|$, and split $\hat w_j = \hat w_j^+ - \hat w_j^-$ into nonnegative parts. Since $\sum_j\hat w_j = 0$ and $\sum_j|\hat w_j| = 1$, both parts sum to $\frac12$.

Put $y_j \coloneqq n\hat w_j^+ + \frac{n}{2J}$ and $\tilde y_j \coloneqq n\hat w_j^- + \frac{n}{2J}$. Then $\sum_jy_j = \sum_j\tilde y_j = n$, both are at least $y_{\min} \coloneqq \frac{n}{2J}$, $\sum_j(y_j - \tilde y_j)\lambda_j^q = 0$ for $0 \le q \le t$, and $\sum_j(y_j - \tilde y_j)f(\lambda_j) = nE^* > \frac34\alpha nM$.

Round $y, \tilde y$ by Lemma~(lem:kl-lagrange)(b) to $N, \tilde N$ and let $\Lambda, \tilde\Lambda$ carry $\lambda_j$ with multiplicities $N_j$ and $\tilde N_j$. Since $n \ge 8J/\alpha$, we get $\tr f(\Lambda) - \tr f(\tilde\Lambda) > \frac34\alpha nM - 2JM \ge \frac12\alpha nM$, while $\tr f(\Lambda) + \tr f(\tilde\Lambda) \le 2nM$. So $(1-\eps)\tr f(\Lambda) > (1+\eps)\tr f(\tilde\Lambda)$ for all $\eps < \alpha/4$, and the acceptance intervals are disjoint.

*Indistinguishability.* Let $\ell \coloneqq \lfloor t/4\rfloor$. If $t \le 3$ then $\ell = 0$ and~(eq:tv-third) already gives one product. Let $t \ge 4$ and $b \coloneqq \ell + 1$. Since $n \ge N_0 \ge 2304J^3b^3 > \ell^2$ by~(eq:N0), the bound~(eq:reduction) applies, and $N_j, \tilde N_j \ge \frac{n}{4J} \ge 2b$. By Lemma~(lem:wishart-goe), replacing the $2J$ Wishart blocks in $\operatorname{BilinearPower}(\cdot; b, 2\ell)$ by shifted GOE blocks costs at most $2J\cdot b^{3/2}(4J/n)^{1/2} = 4J^{3/2}b^{3/2}/\sqrt n \le \frac{1}{12}$ in total variation.

The Gaussianized data consist of $b$ diagonal vectors with law $\mathcal N(\mu_N, 2H_N)$ and $\binom b2$ off-diagonal vectors with law $\mathcal N(0, H_N)$, where $V_{j,q} = \lambda_j^q$ for $0 \le q \le 2\ell$; $V$ has full column rank because $2\ell + 1 < J$. Every entry of $\mu_y$ is a moment of degree at most $2\ell \le t$ and every entry of $H_y$ is a moment of degree at most $4\ell \le t$, so $\mu_y = \mu_{\tilde y}$ and $H_y = H_{\tilde y}$.

By Lemma~(lem:kl-lagrange)(a)--(b) with $y_{\min} = n/(2J)$, each Gaussianized law is within KL divergence $b(b+1)(2\ell+1)J^2/n^2 + bJ^2/(2n) < \frac{1}{288}$ of the common law at $y$, so Pinsker's inequality gives total variation less than $2\sqrt{1/576} = \frac{1}{12}$ between them. The total is below $\frac16 < \frac13$, contradicting~(eq:tv-third) for $\ell$ products.

Derezi\'nski, Epperly, and Meyer~\cite[Theorem~A.1]{DEM26}, building on~\cite{CDLLN24}, prove that $\lfloor t/2\rfloor$ products are needed for additive error $\lesssim \alpha\sqrt n\,t^{-3}\|f(A)\|_{\mathrm F}$ once $n \gtrsim t^4\max(t^2, 1/\alpha)$, for arbitrary $f$ on a bounded set. For $f \ge 0$ we have $\tr f(A) \le \sqrt n\|f(A)\|_{\mathrm F}$, so their result already forces $\Omega(t)$ products for relative error $\eps \lesssim \alpha/t^3$. Theorem~(thm:omega-t) extends this to every $\eps < \alpha/4$, at the price of $\lfloor t/4\rfloor + 1$ instead of $\lfloor t/2\rfloor$ products, with $n \ge N_0 = O(t^6 + t/\alpha)$.

The unifying principle of this section is the following consequence. By part~(a) below, the lower bound is governed by the largest degree $D$ at which the relative error still exceeds $4\eps$. This degree is $t$ for the step $f_t$ on $\Sd$, which is exact at degree $t+1$; it is of order $t\ln(1/\eps)$ for $\phi_t$ and $g_t$; and it is of order $t/\eps$ for the ramp of Theorem~(thm:ramp). Inapproximability at the single degree $t$ cannot separate these cases.

**Corollary (Accuracy-$4\eps$ degree bound).** 
Let $\cS \subseteq \R$ and let $f \colon \cS \to \R_{\ge 0}$ be bounded with $M \coloneqq \sup_{\cS} f \in (0,\infty)$.

- If $\eps \in (0, \frac18)$ and $D \ge 1$ satisfy $\tilde\alpha_D \coloneqq \min(\frac12, E_D(f;\cS)/M) > 4\eps$, then $Q(f, \cS, \eps, n) \ge \lfloor D/4\rfloor + 1$ for every $n \ge N_0(D, \tilde\alpha_D)$.

- On $\cS = [0,1]$, if $\eps \le \frac{1}{8\sqrt e}$ then $Q(\phi_t, [0,1], \eps, n) > \frac{1}{11}t\ln\frac1\eps$, and if $\eps \le \frac{2}{33\sqrt e}$ then $Q(g_t, [0,1], \eps, n) > \frac{1}{14}t\ln\frac1\eps$, for all sufficiently large $n$.

**Proof.** 
*Part (a).* Here $\tilde\alpha_D \in (4\eps, \frac12]$ and $\eps < \tilde\alpha_D/4$, so Theorem~(thm:omega-t) applies at $(D, \tilde\alpha_D)$.

*Part (b) for $\phi_t$.* Let $D \coloneqq \lfloor 2t\ln\frac{1}{8\eps}\rfloor$. Since $\eps \le \frac{1}{8\sqrt e}$, we have $\ln\frac{1}{8\eps} \ge \frac12$, so $D \ge t$. Because $\ln\rho < \frac{1}{2t}$, we get $D\ln\rho < \ln\frac{1}{8\eps}$, so~(eq:minimax) gives $E_D(\phi_t)/\max\phi_t = \frac{1}{2\rho^D} > 4\eps$. Part~(a) yields $Q \ge \frac{D+1}{4} > \frac12t\ln\frac{1}{8\eps} \ge \frac{1}{2(1 + 6\ln2)}t\ln\frac1\eps > \frac{1}{11}t\ln\frac1\eps$.

*Part (b) for $g_t$.* With $D' \coloneqq \lfloor 2t\ln\frac{2}{33\eps}\rfloor \ge t$, the same argument and the bound $\frac{8}{33\rho^{D'}}$ from~(eq:minimax) give $Q > \frac12t\ln\frac{2}{33\eps} \ge \frac{1}{2(1 + 2\ln(33/2))}t\ln\frac1\eps > \frac{1}{14}t\ln\frac1\eps$.

### A continuous ramp that does force the conjectured rate

A slope-$5t$ ramp of width $1/(10t)$ centered at $\frac12$ has degree-$D$ error of order $t/D$, so by Corollary~(cor:log)(a) relative accuracy $\eps$ needs degree of order $t/\eps$. The added term $x$ keeps $x \le r_t(x) \le 2x$. The proof symmetrizes about $\frac12$ to the function $F(y) = \min(1, 5t\sqrt y)$ and reuses the Chebyshev configuration of Section~(sec:finite) at $\eta = 1/(16m^2)$.

**Theorem (A ramp comparable to $x$ forces $\Omega(t/\eps)$).** 
Let $t \ge 1$, $\tau \coloneqq \frac{1}{10t}$, and
\begin{equation}
  r_t(x) \coloneqq x + \tfrac12\min\bigl(1, \max(0, (x - \tfrac12)/\tau)\bigr), \qquad x \in [0,1],
\end{equation}
so that $r_t$ is continuous and strictly increasing with $x \le r_t(x) \le 2x$. Then:

- $r_t$ is $(t, \frac{1}{33})$-inapproximable on $[0,1]$;

- $E_D(r_t;[0,1]) > \min(\frac{1}{22}, \frac{5t}{44D})$ for every integer $D \ge 2$, and in particular $E_D(r_t;[0,1]) > \frac{t}{11D}$ for $D \ge 2t$;

- for every $\eps \in (0, \frac{1}{132}]$ and every $n \ge N_0(\lfloor\frac{t}{66\eps}\rfloor, 4\eps)$, $Q(r_t, [0,1], \eps, n) \ge \lfloor\frac14\lfloor\frac{t}{66\eps}\rfloor\rfloor + 1$.

**Proof.** 
*Symmetrization.* Fix $D \ge 2$, put $m \coloneqq \lfloor D/2\rfloor$, and let $p$ have degree at most $D$ and error $\gamma \coloneqq \max_{[0,1]}|p - r_t|$ against the ramp~(eq:ramp). The even polynomial $q(u) \coloneqq \frac12(p(\frac{1+u}{2}) + p(\frac{1-u}{2}))$ equals $\Psi(u^2)$ with $\deg\Psi \le m$. Since $\frac12(r_t(\frac{1+u}{2}) + r_t(\frac{1-u}{2})) = \frac12 + \frac14F(u^2)$ with $F(y) \coloneqq \min(1, 5t\sqrt y)$, the polynomial $\tilde\Psi \coloneqq \Psi - \frac12$ satisfies $\max_{y\in[0,1]}|\tilde\Psi(y) - \frac14F(y)| \le \gamma$.

*A dual functional.* Set $\eta \coloneqq \frac{1}{16m^2}$, $y_0 \coloneqq 0$, $y_k \coloneqq \eta + (1-\eta)\sin^2\frac{(k-1)\pi}{2m}$ for $1 \le k \le m+1$, $z(y) \coloneqq \frac{1+\eta-2y}{1-\eta}$, $z_0 \coloneqq z(0)$, and $c_k \coloneqq \frac12$ for $k \in \{1, m+1\}$ and $c_k \coloneqq 1$ otherwise. The Chebyshev--Lobatto rule gives $\sum_{k=1}^{m+1}(-1)^{k-1}c_kT_j(z(y_k)) = 0$ for $0 \le j \le m-1$: with $\zeta \coloneqq e^{is\pi/m}$ for $1 \le s \le 2m-1$, the sum $\frac12 + \sum_{r=1}^{m-1}\zeta^r + \frac12\zeta^m = \frac{1+\zeta}{2(1-\zeta)}(1 - (-1)^s)$ is purely imaginary. Hence $\sum_k(-1)^{k-1}c_kR(y_k) = 0$ whenever $\deg R \le m-1$.

Applying this to $R(y) = (P(y) - P(0))/y$ for $\deg P \le m$ gives
\begin{equation}
  \sum_{k=0}^{m+1}w_kP(y_k) = 0, \qquad w_k \coloneqq (-1)^{k-1}\frac{c_k}{y_k}\ (1 \le k \le m+1), \qquad w_0 \coloneqq -\sum_{k\ge1}w_k.
\end{equation}
Evaluating at $P = T_m\circ z$, where $T_m(z(y_k)) = (-1)^{k-1}$ and $T_m(z_0) > 1$ by Lemma~(lem:cheb), gives $w_0 = -S/T_m(z_0)$ with $S \coloneqq \sum_{k\ge1}c_k/y_k$, so $\sum_k|w_k| = S(1 + 1/T_m(z_0)) < 2S$.

*Size of the weights.* We have $c_1/y_1 = 8m^2$. Concavity gives $\sin\frac{j\pi}{2m} \ge \frac jm$, so $y_2 \ge \frac{1}{m^2} = 16y_1$ and $y_{j+1} > \frac{15}{16}\frac{j(j-1)}{m^2}$ for $2 \le j \le m$. Hence $S \le 8m^2 + m^2 + \frac{16}{15}m^2\sum_{j\ge2}(\frac{1}{j-1} - \frac1j) < 11m^2$.

*The lower bound.* Since $F(0) = 0$ and~(eq:ramp-dual) gives $\sum_kw_k\tilde\Psi(y_k) = 0$, the error is at least $|\sum_kw_k\frac14F(y_k)|/\sum_k|w_k|$. The ratios $a_k \coloneqq F(y_k)/y_k = \min(1/y_k, 5t/\sqrt{y_k})$ decrease strictly with $a_2 \le \frac14a_1$, so pairing consecutive terms gives $\sum_{k\ge1}(-1)^{k-1}c_ka_k > \frac12a_1 - a_2 \ge \frac14a_1 = \min(4m^2, 5mt)$. Therefore
\[
  \gamma \ge \frac{\frac14\sum_{k\ge1}(-1)^{k-1}c_ka_k}{S(1 + 1/T_m(z_0))} > \frac{\min(4m^2, 5mt)}{88m^2} \ge \min\Bigl(\frac{1}{22}, \frac{5t}{44D}\Bigr),
\]
using $m \le D/2$. This proves~(b), and for $D \ge 2t$ the minimum is at least $\frac{t}{11D}$.

*Parts (a) and (c).* Taking $D = \max(2, t)$ (and $E_1 \ge E_2$ when $t = 1$) gives $E_t(r_t;[0,1]) > \frac{1}{22}$; dividing by $\max r_t = \frac32$ proves~(a). For~(c), $d_\eps \coloneqq \lfloor\frac{t}{66\eps}\rfloor \ge 2t$, and~(b) gives $E_{d_\eps}(r_t)/\frac32 > \frac{2t}{33d_\eps} \ge 4\eps$; Theorem~(thm:omega-t) at degree $d_\eps$ concludes.

### Zero sets

Every positive example in this paper has a single zero, at $0$. The next theorem shows why this matters: any nondegeneracy hypothesis that permits infinitely many zeros cannot rescue a dimension-free rate.

**Theorem (Zero-set threshold).** 
Let $\cS \subseteq \R$, let $f \colon \cS \to \R_{\ge0}$ with $f(\lambda_*) > 0$ for some $\lambda_* \in \cS$, let $Z(f) \coloneqq \{\lambda \in \cS : f(\lambda) = 0\}$, and let $\eps \in (0,1)$.

- If $q \ge 1$ and $\mu_1, \dots, \mu_{2q+1} \in Z(f)$ are distinct, let $L_j$ be the Lagrange basis on these points and $\Lambda_q \coloneqq \sum_jL_j(\lambda_*)^2$. Then $Q(f, \cS, \eps, n) \ge q+1$ for all
\begin{equation}
  n \ge N_1 \coloneqq \max\bigl(1152(2q+1)^3(q+1)^3,\ \lceil 72(q+1)(q+6)(2q+1)\Lambda_q\rceil\bigr).
\end{equation}

- If $Z(f)$ is infinite, then $Q(f, \cS, \eps, n) \to \infty$ as $n \to \infty$.

**Proof.** 
*Two spectra.* Set $J \coloneqq 2q+1$ and $b \coloneqq q+1$, and choose $N_1, \dots, N_J \in \{\lfloor n/J\rfloor, \lceil n/J\rceil\}$ summing to $n$ with $N_1 = \lceil n/J\rceil$. Compare $\Lambda^{(0)} \coloneqq \operatorname{diag}(\mu_1^{[N_1]}, \dots, \mu_J^{[N_J]})$, with $\tr f(\Lambda^{(0)}) = 0$, against $\Lambda^{(1)}$, obtained by replacing one copy of $\mu_1$ by $\lambda_*$, with $\tr f(\Lambda^{(1)}) = f(\lambda_*) > 0$. The acceptance intervals $\{0\}$ and $[(1-\eps)f(\lambda_*), \infty)$ are disjoint.

*Gaussianization.* Since $n \ge N_1 > q^2$, Lemma~(lem:reduction) applies with $q$ products. Replacing the $2J$ bulk Wishart blocks, each with $N_j \ge \frac{n}{2J} \ge 2b$ degrees of freedom, by shifted GOE blocks costs at most $2\sqrt2J^{3/2}b^{3/2}/\sqrt n \le \frac1{12}$ in total variation by~(eq:wishart-goe) and~(eq:N1). The rank-one spike $g_*g_*^\top$ with $g_* \sim \mathcal N(0, I_b)$ is kept exact.

*KL bound.* With $\mathbf v_x \coloneqq (x^r)_{0\le r\le 2q}$, the Vandermonde identity gives $(V^\top)^{-1}\mathbf v_x = (L_j(x))_j$. Hence $H \coloneqq V^\top\operatorname{diag}(N)V$ satisfies $\kappa_1 \coloneqq \mathbf v_{\mu_1}^\top H^{-1}\mathbf v_{\mu_1} = 1/N_1 \le J/n$ and $\kappa_* \coloneqq \mathbf v_{\lambda_*}^\top H^{-1}\mathbf v_{\lambda_*} = \sum_jL_j(\lambda_*)^2/N_j \le 2J\Lambda_q/n$.

Conditionally on $g_*$, the diagonal entries shift in mean by $-\mathbf v_{\mu_1} + g_{*,i}^2\mathbf v_{\lambda_*}$ and in covariance by $-2\mathbf v_{\mu_1}\mathbf v_{\mu_1}^\top$, and the off-diagonal entries by $g_{*,i}g_{*,i'}\mathbf v_{\lambda_*}$ and $-\mathbf v_{\mu_1}\mathbf v_{\mu_1}^\top$. Lemma~(lem:kl-lagrange)(a), $(u+v)^\top H^{-1}(u+v) \le 2u^\top H^{-1}u + 2v^\top H^{-1}v$, $\mathbb{E}g_{*,i}^4 = 3$, and $\mathbb{E}g_{*,i}^2g_{*,i'}^2 = 1$ give
\[
  \mathbb{E}_{g_*}\mathrm{KL} \le \frac{b(b+1)}{4}\kappa_1^2 + \frac b2\kappa_1 + \frac{b(b+5)}{4}\kappa_* < \frac{1}{1000} + \frac{1}{144} < \frac{1}{72}
\]
by~(eq:N1). Convexity of total variation, Jensen's inequality, and Pinsker's inequality bound the remaining total variation by $\frac{1}{12}$, so the total is below $\frac16 < \frac13$, contradicting~(eq:tv-third).

*Part (b).* If $Z(f)$ is infinite, part~(a) applies for every $q \ge 1$.

## Verification and Acknowledgments

The language models Gemini 4 Carbon, Gemini 4 Neon, Claude Opus 5.5, and Gemini Helium did the heavy lifting on both the proof and the prose; the author claims no mastery of the subject. A computer-checked Lean proof of the main result is archived at <https://doi.org/10.5281/zenodo.25545176>. The formalization is independently verified and registered in the Palomar Registry (`PALOMAR-2026-12-23-000089`, <https://palomar-registry.org/entry?id=PALOMAR-2026-12-23-000089&version=1>).

## References

- **[Ach56]** N.~I.~Achieser, *Theory of approximation*, Frederick Ungar Publishing, New York, 1956.

- **[BHSW20]** M.~Braverman, E.~Hazan, M.~Simchowitz, and B.~Woodworth, *The gradient complexity of linear regression*, Conference on Learning Theory (COLT), PMLR **125** (2020), 627--647; <https://proceedings.mlr.press/v125/braverman20a.html>.

- **[CDLLN24]** S.~Chewi, J.~de~Dios~Pont, J.~Li, C.~Lu, and S.~Narayanan, *Query lower bounds for log-concave sampling*, J.\ ACM **71** (2024), no.~4, 1--42; [doi:10.1145/3673651](https://doi.org/10.1145/3673651).

- **[DEM26]** M.~Derezi\'nski, E.~N.~Epperly, and R.~A.~Meyer, *The matrix-vector complexity of $Ax=b$*, Conference on Learning Theory (COLT), 2026; [arXiv:2602.04842](https://arxiv.org/abs/2602.04842).

- **[Gil08]** M.~B.~Giles, *Multilevel Monte Carlo path simulation*, Oper.\ Res.\ **56** (2008), no.~3, 607--617; [doi:10.1287/opre.1070.0496](https://doi.org/10.1287/opre.1070.0496).

- **[Gir89]** D.~A.~Girard, *A fast `Monte-Carlo cross-validation' procedure for large least squares problems with noisy data*, Numer.\ Math.\ **56** (1989), no.~1, 1--23; [doi:10.1007/BF01395775](https://doi.org/10.1007/BF01395775).

- **[HMT11]** N.~Halko, P.-G.~Martinsson, and J.~A.~Tropp, *Finding structure with randomness: probabilistic algorithms for constructing approximate matrix decompositions*, SIAM Rev.\ **53** (2011), no.~2, 217--288; [doi:10.1137/090771806](https://doi.org/10.1137/090771806).

- **[Hel23]** E.~Helly, *\"Uber Mengen konvexer K\"orper mit gemeinschaftlichen Punkten*, Jahresber.\ Deutsch.\ Math.-Verein.\ **32** (1923), 175--176.

- **[Hut89]** M.~F.~Hutchinson, *A stochastic estimator of the trace of the influence matrix for Laplacian smoothing splines*, Comm.\ Statist.\ Simulation Comput.\ **18** (1989), no.~3, 1059--1076; [doi:10.1080/03610918908812806](https://doi.org/10.1080/03610918908812806).

- **[Mey24]** R.~A.~Meyer, *Towards optimal matrix-vector complexity in numerical linear algebra*, Ph.D.\ thesis, New York University, 2024; <https://ram900.com/assets/thesis-main_final_v3.pdf>.

- **[Mey26]** R.~A.~Meyer, *A non-asymptotic bound on the TV distance between a Wishart matrix and an appropriately scaled GOE matrix*, preprint, 2026; [arXiv:2606.16018](https://arxiv.org/abs/2606.16018).

- **[MMMW21]** R.~A.~Meyer, C.~Musco, C.~Musco, and D.~P.~Woodruff, *Hutch++: Optimal stochastic trace estimation*, Symposium on Simplicity in Algorithms (SOSA), SIAM, 2021; [arXiv:2010.09649](https://arxiv.org/abs/2010.09649).
