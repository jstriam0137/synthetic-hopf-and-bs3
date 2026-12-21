{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module FibreSeventeen where

-- The two axes cover every eighth multiple in degree 17. Apply the
-- cyclic calculation to the detector with kernel killed by two.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Empty using (⊥; isProp⊥)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.HITs.Sn using (S₊∙)
open import Cubical.HITs.Susp using (north)
open import Cubical.HITs.Wedge using (fold⋁)
import Cubical.HITs.Pushout as P
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.Truncation as Tr
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.Group.Base using (π'; 1π'; π'Gr; π'∘∙Hom)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_)
open import Cubical.Algebra.Group.Morphisms using (isInIm)
open import RimPairConnected using (F; module Pair; module At)
open import RimPairMoore using (V; Model)
open import RimSphere using (module M)
open import ThirteenAlphaBeta using (αβ)
import RimPairMoore as Upper
import RimPairLower as Lower
import RimPairDetector as Detector
import RimCrossTest as Test
import FibreLine

Covers : V → Type₀
Covers v = (y : π' 17 F) →
  isInIm (π'∘∙Hom 16 (Pair.f v)) (pos 8 ℤ[ π'Gr 16 F ]· y)

private
  module A = FibreLine.At (fold⋁ ∘ M.J₂.W) refl
  module Choose (v : V) (cw : isConnectedFun 13 (fst (Pair.f v)))
      (m : Model v) (p : fst (snd (snd m)) (P.inl tt) ≡ north) (t : Lower.Model v) where
    module D = Detector.At v cw m p
    module R = A.With (fst (Pair.f v)) cw (fst t) (fst (snd t))
      (fst (snd (snd t))) (snd (snd (snd t))) D.U D.connected (Tr.isOfHLevelTrunc 21) D.d

    abstract
      enough : Covers v
      enough y = T.rec T.squash₁ (λ { (a , line) →
        Test.At.cover v cw R.D R.read D.kernel a line y }) R.cyclic

  abstract
    combine : (v : V) (cw : isConnectedFun 13 (fst (Pair.f v))) → Model v → Covers v
    combine v cw m y = T.rec T.squash₁ (λ t → Tr.rec T.squash₁
      (λ p → Choose.enough v cw m p t y)
      (fst (isConnectedPath 1 (isConnectedSubtr 2 13
        (isConnectedSusp 14 (isConnectedCofib 12 {f = fst (Pair.f v)} cw)))
        (fst (snd (snd m)) (P.inl tt)) north))) (Lower.lower v cw m)

abstract
  cover : T.∥ Σ[ v ∈ (S₊∙ 10 →∙ F) ] Covers v ∥₁
  cover = T.map (λ { (v , cw , m) → v , combine v cw m }) Upper.exists

  nonzero : αβ ≡ 1π' 28 → ⊥
  nonzero p = T.rec isProp⊥ (λ { (v , c) → Test.Detection.detects v c p }) cover
