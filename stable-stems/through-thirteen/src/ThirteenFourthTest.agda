{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ThirteenFourthTest where

-- The marked product can be tested before attaching the third
-- James cell. This uses the order-three reflection theorem.
open import Cubical.Foundations.Prelude
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Group.Base using (1π')
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInKer)
open import Cubical.Foundations.Univalence using (hPropExt)
open import ThreeByThree using (send)
open import FourthReflection using (enter; reflect; read; s; module V)
open import ThirteenFive using (criterion)
open import ThirteenAlphaBeta using (αβ)
open import AlphaBetaRise using (product; first; first-three)
open IsGroupHom

abstract
  test : isInKer enter first ≡ (αβ ≡ 1π' 28)
  test = hPropExt (ST.squash₂ _ _) (ST.squash₂ _ _)
    (λ p → transport criterion (sym (read first) ∙ cong (Iso.fun (fst V.adj))
      (cong (fst s) p ∙ pres1 (snd s)) ∙ pres1 (snd V.adj)))
    (λ p → reflect product (send {n = 3} enter first first-three) (transport (sym criterion) p))
