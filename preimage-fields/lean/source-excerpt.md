# Manuscript statement snapshot

These passages are transcribed from the working copy of
`pcf/latex/preimage-fields.tex` on 2026-11-12. The complete source file had
SHA-256 `51e8226ddb14855bc171dcf4528768f90cc41c15fc74c6290fbf97263234c5ad`.
Only trailing whitespace was removed. This tracked excerpt makes the compared definitions and theorem inspectable
without including the whole draft manuscript in the Palomar project.

## Conventions and definitions (source lines 51–82)

```tex
\section{Conventions and statement}

A variety over a field is an integral separated scheme of finite type.
All residue fields below are viewed in a fixed algebraic closure
\(\overline K\) after choosing embeddings. Write \(\branch(\phi)\)
for the normalized branch locus of a finite surjective map \(\phi\).
For a morphism of normal varieties this is the union of integral effective divisors in the target that have a positive ramification degree.
For a morphism of varieties which aren't necessarily normal, this is the image of the branch locus on the normalization \cite[Definition~2.2]{DLTW26}.

\begin{definition}[Postcritical set and PCF]\label{def:pcf}
Let \(\phi:X\to X\) be a finite surjective morphism of a variety over
a field \(K\) of characteristic zero.
\begin{enumerate}
\item The \emph{postcritical set} \(\PC(\phi)\) is the union of the
  forward images \(\phi^n(\branch(\phi))\), for \(n\geq0\).
\item The map \(\phi\) is \emph{post-critically finite} (PCF) if
  \(\PC(\phi)\) has finitely many irreducible components.
\end{enumerate}
\end{definition}

PCF is preserved by normalization \cite[Lemma~5.4]{DLTW26}.
For normal \(X\), the postcritical set is a finite union of integral
effective divisors when \(\phi\) is PCF.

\begin{definition}\label{def:preimage-fields}
Let \(K\) be the fraction field of a Dedekind domain \(R\), let
\(\phi:X\to X\) be finite surjective, and let \(x\in X\) be closed.
For \(n\geq0\), let \(K_n(x)\subseteq\overline K\) be the compositum
of all \(K\)-conjugates of the fields \(\kappa(\beta)\), where
\(\beta\) ranges over the points of \(\phi^{-n}(x)\). The
\emph{inverse-image field} is \(K_\infty(x)=\bigcup_n K_n(x)\).
\end{definition}
```

## Main theorem (source lines 109–116)

```tex
\begin{theorem}[Finite ramification]\label{thm:ramification}
Let \(R\) be a Dedekind domain with fraction field \(K\) of
characteristic zero. Let \(X\) be a variety over \(K\), let
\(\phi:X\to X\) be finite, surjective and PCF, and let \(x\in X\)
be a closed point. There is a finite set \(S\) of nonzero primes of
\(R\) such that \(K_n(x)/K\) is unramified outside \(S\) for every
\(n\geq0\). In particular \(K_\infty(x)/K\) is finitely ramified.
\end{theorem}
```

The two interpretive differences are stated in `fidelity.md` and in the
Palomar metadata: Lean requires `φ` to be over `K` and reads “positive
ramification degree” as ramification index greater than one.
