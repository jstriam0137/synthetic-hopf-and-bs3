{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Geometry.SmashInnerCofiberOrder where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.HITs.Pushout.Base using (cofib∙)
open import Cubical.HITs.SmashProduct.Base using (_⋀→∙_)
import HopfInvariantOne.Geometry.SmashPushoutProduct as Product
import HopfInvariantOne.Geometry.SmashStaircase as Grid
import HopfInvariantOne.Geometry.IteratedCofiberOppositeArm as Opposite

module At {ℓ : Level} {A A′ B B′ : Pointed ℓ} (f : A →∙ A′) (g : B →∙ B′) where
  module P = Product.Construction f g using (Target; vertical-first; horizontal-forward)
  module O = Opposite.At ((idfun∙ A ⋀→∙ g) .fst) ((f ⋀→∙ idfun∙ B) .fst)
    ((f ⋀→∙ idfun∙ B′) .fst) ((idfun∙ A′ ⋀→∙ g) .fst)
    (λ x t → Grid.smash-square f g t .fst x) using (quotient; enter; inverse)

  middle = cofib∙ ((idfun∙ A′ ⋀→∙ g) .fst)
  normal : typ middle → typ P.Target
  normal x = P.horizontal-forward .fst (O.enter x)
  opaque
    computes : (x : typ middle) → P.vertical-first .fst .fst (O.quotient x) ≡ normal x
    computes x = cong (P.horizontal-forward .fst) (O.inverse x)
