{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module StemSeven.PairQuotient where

-- Collapse the four-skeleton once, then push this quotient forward
-- along each pair of attaching maps. Pasting the pushouts identifies
-- each relative quotient with the corresponding two-cell complex.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.Pointed using (Pointed₀; typ; pt)
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism using (isoToEquiv)
open import Cubical.Data.Unit using (tt)
open import Cubical.HITs.Sn using (S₊; sphereConnected)
import Cubical.HITs.Pushout as P
open import Cubical.Homotopy.Connected
open import StemSeven.PairCollapse using (collapse; pair; inc)

private
  Retract : Type₀ → Type₀ → Type₀
  Retract A B = Σ[ f ∈ (A → B) ] Σ[ g ∈ (B → A) ] ((x : A) → g (f x) ≡ x)

  retract : {A B : Type₀} → A ≃ B → Retract A B
  retract e = fst e , invEq e , retEq e

  cell : {A B : Type₀} (a : A → B) → isConnected 7 A → isConnectedFun 7 (inc a)
  cell a c = inrConnected 7 (λ _ → tt) a (isConnected→isConnectedFun 7 c)

module Q {X4 : Type₀}
  (a4 : S₊ 4 → X4)
  (a5 : S₊ 5 → P.cofib a4)
  (a6 : S₊ 6 → P.cofib a5)
  (a7 : S₊ 7 → P.cofib a6)
  (a8 : S₊ 8 → P.cofib a7)
  (a9 : S₊ 9 → P.cofib a8) where

  private
    X6 = P.cofib a5
    X8 = P.cofib a7
    X10 = P.cofib a9

    f : X4 → X6
    f = inc a5 ∘ inc a4
    g : X6 → X8
    g = inc a7 ∘ inc a6
    h : X8 → X10
    h = inc a9 ∘ inc a8

  Y6 : Pointed₀
  Y6 = P.cofib∙ f
  q6 : X6 → typ Y6
  q6 = P.inr

  Y8 : Pointed₀
  Y8 = P.Pushout q6 g , P.inl (pt Y6)
  i : typ Y6 → typ Y8
  i = P.inl
  q8 : X8 → typ Y8
  q8 = P.inr

  Y10 : Pointed₀
  Y10 = P.Pushout q8 h , P.inl (pt Y8)
  j : typ Y8 → typ Y10
  j = P.inl
  q10 : X10 → typ Y10
  q10 = P.inr

  u : S₊ 5 → S₊ 5
  u = collapse ∘ a5
  v : S₊ 7 → S₊ 7
  v = collapse ∘ a7

  abstract
    ci : isConnectedFun 7 i
    ci = inlConnected 7 q6 g (isConnectedComp (inc a7) (inc a6) 7
      (cell a7 (isConnectedSubtr 7 1 (sphereConnected 7)))
      (cell a6 (sphereConnected 6)))

    cj : isConnectedFun 7 j
    cj = inlConnected 7 q8 h (isConnectedComp (inc a9) (inc a8) 7
      (cell a9 (isConnectedSubtr 7 3 (sphereConnected 9)))
      (cell a8 (isConnectedSubtr 7 2 (sphereConnected 8))))

    first : Retract (typ Y6) (P.cofib u)
    first = retract (pair a4 a5)

    next : Retract (P.cofib i) (P.cofib v)
    next = retract (compEquiv
      (isoToEquiv (P.PushoutDistr.PushoutDistrIso (λ _ → tt) q6 g)) (pair a6 a7))

    last : Retract (P.cofib j) (P.cofib (collapse ∘ a9))
    last = retract (compEquiv
      (isoToEquiv (P.PushoutDistr.PushoutDistrIso (λ _ → tt) q8 h)) (pair a8 a9))

    descend : {D : Type₀} (r : X10 → D) (d : D) → ((x : X4) → r (h (g (f x))) ≡ d) →
      Σ[ s ∈ (typ Y10 → D) ] ((x : X10) → s (q10 x) ≡ r x)
    descend {D} r d p = r10 , λ _ → refl
      where
      r6 : typ Y6 → D
      r6 (P.inl tt) = d
      r6 (P.inr x) = r (h (g x))
      r6 (P.push x t) = p x (~ t)

      r8 : typ Y8 → D
      r8 (P.inl x) = r6 x
      r8 (P.inr x) = r (h x)
      r8 (P.push x t) = r (h (g x))

      r10 : typ Y10 → D
      r10 (P.inl x) = r8 x
      r10 (P.inr x) = r x
      r10 (P.push x t) = r (h x)
