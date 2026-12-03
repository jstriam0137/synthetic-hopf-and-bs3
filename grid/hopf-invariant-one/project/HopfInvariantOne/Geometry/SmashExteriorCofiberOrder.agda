{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Geometry.SmashExteriorCofiberOrder where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.HITs.Pushout.Base using (cofib∙)
open import Cubical.HITs.SmashProduct.Base using (_⋀→∙_)
import HopfInvariantOne.Geometry.CofiberCounit as Cof
import HopfInvariantOne.Geometry.SmashPushoutProduct as Prod
import HopfInvariantOne.Geometry.SmashStaircase as Grid
import HopfInvariantOne.Geometry.IteratedCofiberOneArm as One

module At {ℓ : Level} {A A′ B B′ : Pointed ℓ} (f : A →∙ A′) (g : B →∙ B′) where
  module P = Prod.Construction f g using (Target; vertical-first; module AtB'; order-agreement; quotient-square)
  module O = One.At ((idfun∙ A ⋀→∙ g) .fst) ((f ⋀→∙ idfun∙ B) .fst)
    ((f ⋀→∙ idfun∙ B′) .fst) ((idfun∙ A′ ⋀→∙ g) .fst)
    (λ x t → Grid.smash-square f g t .fst x) using (quotient; outer; interchange)

  middle = cofib∙ ((f ⋀→∙ idfun∙ B′) .fst)
  factor : middle →∙ P.Target
  factor = (idfun∙ (cofib∙ (f .fst)) ⋀→∙ Cof.PointedArrow.quotient g) ∘∙ P.AtB'.forward

  opaque
    one-arm : (x : typ middle) → P.vertical-first .fst .fst (O.outer x) ≡ factor .fst x
    one-arm x = (λ t → P.vertical-first .fst .fst (O.interchange x (~ t)))
      ∙ (λ t → P.order-agreement t .fst (O.quotient x)) ∙ (λ t → P.quotient-square t .fst x)
