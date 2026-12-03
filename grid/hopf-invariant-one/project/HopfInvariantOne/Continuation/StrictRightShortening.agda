{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Continuation.StrictRightShortening where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Fiber using (fiber∙)
open import Cubical.Foundations.Pointed.Homogeneous using (isHomogeneous; →∙Homogeneous≡)
open import Cubical.Foundations.GroupoidLaws using (lUnit)
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.Data.Sigma using (ΣPathP)
open import HopfInvariantOne.Geometry.HomotopyLES using (πAb; πAbMap)
open import HopfInvariantOne.Serre.RelativeFiberValues using (square-value)
import HopfInvariantOne.Geometry.StrictIntervalCycleLifts as Lifts
import HopfInvariantOne.Geometry.RelativeCofiberSquareEvaluation as R
import HopfInvariantOne.Geometry.LayerEvaluationDuality as D

module At {A B C : Pointed₀} (f : A →∙ B) (g : B →∙ C) where
  private h = g ∘∙ f
  C′ : Pointed₀
  C′ = typ C , h .fst (pt A)
  strict : A →∙ C′
  strict = h .fst , refl
  rebase : C′ →∙ C
  rebase = (λ y → y) , h .snd
  square : rebase ∘∙ strict ≡ g ∘∙ f
  square = ΣPathP (refl , sym (lUnit (h .snd)))
  module N = R.At strict g f rebase square
  map = N.S.C.map
  quotient = N.S.C.quotient-square
  module Along (hf : isHomogeneous (fiber∙ f)) (hg : isHomogeneous (fiber∙ g)) (q : ℕ) where
    private
      module L = Lifts.At f g hf q
      same : N.S.T.on-fiber ≡ L.read
      same = →∙Homogeneous≡ hg (funExt λ { (x , e) →
        square-value strict g f rebase square (x , e) ∙ ΣPathP (refl , sym (lUnit (e ∙ h .snd))) })
    reads : (x : πAb q (fiber∙ strict) .fst) →
      πAbMap (suc q) map .fst (D.relative-to-cofiber q strict .fst x) ≡
      D.relative-to-cofiber q g .fst (πAbMap q L.read .fst x)
    reads x = N.In.comparison q x ∙ cong (D.relative-to-cofiber q g .fst)
      (cong (λ k → πAbMap q k .fst x) same)
