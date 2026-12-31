{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ProbeTopBockstein where

-- Reduce the Bockstein of an arbitrary degree-62 class.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomFun∙)
import Cubical.HITs.SetTruncation as ST
open import HopfInvariantOne.Geometry.SteenrodConnecting using (SqRed⁺; SqRed⁺-natural)
open import AdamsTerms using (H; module At)
open import SteenrodOnClasses using (first-word)
open import SuspendedProjectiveClass using (K)
import SphereReductionDomain
import IntegralFirstSquare
open ST using (∣_∣₂)

module I = SphereReductionDomain.At 62
module E = IntegralFirstSquare.Degree 60

private
  module A = At (K 62) using (module R)
  ι : fst (H (K 62) 62)
  ι = ∣ idfun∙ (K 62) ∣₂

  abstract
    reads : ∣ I.s ∘∙ E.β ∣₂ ≡ SqRed⁺ 62 1 ι
    reads = E.reads ∙ A.R.faithful 63 _ _
      (first-word {X = K 62} {n = 62} ι ∙ sym (A.R.square 62 1 ι))

module On (G : Pointed₀) where
  abstract
    pull : (f : G →∙ K 62) → ∣ I.s ∘∙ (E.β ∘∙ f) ∣₂ ≡ SqRed⁺ 62 1 ∣ f ∣₂
    pull f = cong ∣_∣₂ (sym (∘∙-assoc I.s E.β f)) ∙ cong (coHomFun∙ 63 f) reads
      ∙ SqRed⁺-natural 62 1 f ι ∙ cong (SqRed⁺ 62 1) (cong ∣_∣₂ (∘∙-idʳ f))
