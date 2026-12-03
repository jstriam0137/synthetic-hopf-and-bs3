{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Geometry.SmashInnerLocalBoundary where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Sigma
open import Cubical.HITs.Pushout.Base using (cofib∙)
open import Cubical.HITs.Susp.Base using (Susp∙; suspFun∙)
open import Cubical.HITs.SmashProduct.Base using (_⋀∙_; _⋀→∙_)
import HopfInvariantOne.Geometry.CofiberCounit as Cof
import HopfInvariantOne.Geometry.SmashStaircase as Grid
import HopfInvariantOne.Geometry.SmashPushoutProduct as Prod
import HopfInvariantOne.Geometry.IteratedCofiberInterchange as Order

open import HopfInvariantOne.Geometry.CofiberConnectingOrientation using (module Transport)
module At {ℓ : Level} {A A′ B B′ : Pointed ℓ} (f : A →∙ A′) (g : B →∙ B′) where
  module P = Prod.Construction f g using (Target; vertical-first)
  module O = Order.Construction ((f ⋀→∙ idfun∙ B) .fst) ((idfun∙ A ⋀→∙ g) .fst)
    ((idfun∙ A′ ⋀→∙ g) .fst) ((f ⋀→∙ idfun∙ B′) .fst)
    (λ x t → Grid.smash-square f g (~ t) .fst x)
  middle = cofib∙ ((idfun∙ A ⋀→∙ g) .fst)
  collapse = O.First.collapse

  vertical : cofib∙ O.First.relative ≃∙ P.Target
  vertical = P.vertical-first
  module T = Transport {U = cofib∙ O.First.relative} {T = P.Target}
    {S = O.First.P} {V = typ (A′ ⋀∙ B′)} {M = typ middle}
    O.First.attachment O.first-order vertical (Cof.connecting∙ O.First.relative) collapse O.first-connecting
  open T public using (local; Form; form; change)
