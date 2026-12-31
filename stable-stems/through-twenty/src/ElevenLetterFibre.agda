{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ElevenLetterFibre where

-- Integral EHP exactness through π₄₁ of S¹¹.

open import Cubical.HITs.Sn using (S₊∙; sphereConnected)
open import Cubical.Homotopy.Freudenthal using (isConnectedσ)

private module ElevenLetterRange where
  -- Through the third word, it suffices to compute the quadratic
  -- and cubic coefficients. The intervening columns are empty.
  open import Cubical.Foundations.Prelude
  open import Cubical.Foundations.Equiv using (isEquiv)
  open import Cubical.Functions.Embedding using (isEmbedding)
  open import Cubical.Data.Nat using (ℕ; _+_)
  open import Cubical.Algebra.AbGroup.Base using (AbGroup)
  import Cubical.HITs.SetTruncation as S
  open import Cubical.Homotopy.Connected using (isConnectedPath; isConnectedSubtr)
  open import Cubical.Homotopy.EilenbergMacLane.Base using (EM)
  open import ElevenLetterColumns using (U; V; module Extend; module Domain)
  import ElevenLetterColumns as R
  import OddJames as O
  import JamesColumnInterval
  import SuspensionColumns as Columns

  module On (h : U → V) (A : AbGroup ℓ-zero) where
    private
      module C = Columns.For.On (S₊∙ 11) V
        (isConnectedSubtr 3 20 (isConnectedPath 23 (sphereConnected 23) _ _)) h A
      module I = C.Initial 20 (isConnectedσ 10 {A = S₊∙ 11} (sphereConnected 11))
        (isConnectedSubtr 22 1 (isConnectedPath 23 (sphereConnected 23) _ _))
      module N = R.Away A
      module D = Domain.On A

      module I₀ = JamesColumnInterval.At 9 V (isConnectedSubtr 3 20 (isConnectedPath 23 (sphereConnected 23) _ _))
      module Gap = I₀.On.Given h A D.away N.away

      off : (n : ℕ) → isContr (N.H (11 + n)) → isContr (N.H n)
        → isContr (D.H (11 + n)) → isEquiv (C.column (11 + n))
      off n p q = C.vanishing (11 + n) p (subst (λ Z → isContr S.∥ (V → Z) ∥₂)
        (sym (O.On.sphere A 11 n)) q)

      abstract
        first : C.Below 21
        first = I.through , off 10 (N.away 0 20 0 refl) (N.away 0 9 11 refl) (D.away 1 9 0 refl)

    abstract
      embedding : isEquiv (C.column 22) → isEquiv (C.column 33)
        → isEmbedding (Extend.compare A 43 h)
      embedding quadratic cubic = C.embedding 43 (Gap.block 2 (Gap.block 1 (first , quadratic) , cubic))

open import Cubical.Foundations.Prelude hiding (lower)
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Isomorphism using (invIso)
open import Cubical.Functions.Embedding using (isEquiv→isEmbedding)
open import Cubical.Data.Sigma using (fiberProjIso)
open import Cubical.HITs.Susp using (toSuspPointed)
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.Group.LES using (module π'LES)

open import FibreCohomology using (fibre)
open import SixFibreDetection using (All)
import JamesBottomLift as Lift
open import ElevenLetterColumns public using (James; Agreement; extension)
import ElevenLetterColumns as C
module Range = ElevenLetterRange
import CohomologicalFibreRange
import LoopHopf

module L = LoopHopf.Between (S₊∙ 11) (S₊∙ 22)
module On (h : James) (p : Agreement h) where
  private module F = π'LES h
  j = Lift.FibreLift.lift h (toSuspPointed (S₊∙ 11)) (fst p)
  module G = π'LES j

  abstract
    connected-projection : isConnectedFun 22 (λ (a : typ F.fib) → fst a)
    connected-projection x = isConnectedRetractFromIso 22
      (invIso (fiberProjIso _ (λ x → fst h x ≡ refl) x))
      (isConnectedPath 22 (isConnectedPath 23 (sphereConnected 23) _ _) _ _)

    first : isConnected 12 (typ F.fib)
    first = connectedFunPresConnected 12 {f = fst}
      (isConnectedPath 12 (sphereConnected 12) _ _) (isConnectedFunSubtr 12 10 _ connected-projection)

    second : isConnected 21 (typ G.fib)
    second = isConnectedFunCancel' (fst j) fst 21 connected-projection
      (isConnectedFunSubtr 21 1 _ (isConnectedσ 10 {A = S₊∙ 11} (sphereConnected 11))) (pt F.fib)

    acyclic : All G.fib 41
    acyclic A = fibre (fst j) (isConnectedSubtr 3 9 first) A 41
      (isEquiv→isEmbedding (C.restriction (fst h) refl (fst j) (λ _ → refl)
        A 42 (Range.On.embedding (fst h) A B.twenty-two B.thirty-three))) (pt F.fib)
      where module B = C.On h (snd p) A

  module RangeOf = CohomologicalFibreRange.At j 41 (isConnectedSubtr 3 18 second) acyclic
