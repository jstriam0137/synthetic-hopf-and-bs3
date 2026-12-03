{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Geometry.SmashCofiberRightFactorNaturality where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.HITs.Pushout.Base using (cofib∙)
open import Cubical.HITs.SmashProduct.Base using (_⋀∙_; _⋀→∙_; ⋀comm→∙)
open import Cubical.HITs.SmashProduct.SymmetricMonoidal using (⋀comm-sq)
import HopfInvariantOne.Geometry.SmashCofiberSwapArrows as Arrow
import HopfInvariantOne.Geometry.SmashCofiberSwapNaturality as Swap
import HopfInvariantOne.Geometry.SmashCofiberFactorNaturality as Factor
import HopfInvariantOne.Geometry.NaturalSmashCofiber as Can

module At {ℓ : Level} {A A′ B B′ : Pointed ℓ} (f : A →∙ A′) (g : B →∙ B′) where
  module O = Arrow.At f g using (module V; module H; module X; module Y)
  module C = Swap.At f g using (square)
  module L = Factor.Construction g f using (cofiber-map; smash-map; forward-square)
  module S = Can.Right A g using (forward; equivalence)
  module T = Can.Right A′ g using (forward; equivalence)
  private
    l = Can.Left.forward g A
    l′ = Can.Left.forward g A′
    before : cofib∙ (g .fst) ⋀∙ A →∙ A ⋀∙ cofib∙ (g .fst)
    before = ⋀comm→∙
    after : cofib∙ (g .fst) ⋀∙ A′ →∙ A′ ⋀∙ cofib∙ (g .fst)
    after = ⋀comm→∙

  smash = f ⋀→∙ idfun∙ (cofib∙ (g .fst))
  relative = O.V.map

  natural : T.forward ∘∙ relative ≡ smash ∘∙ S.forward
  natural =
    ∘∙-assoc after (l′ ∘∙ O.Y.map) relative
    ∙ cong (after ∘∙_) (∘∙-assoc l′ O.Y.map relative
      ∙ cong (l′ ∘∙_) C.square
      ∙ sym (∘∙-assoc l′ O.H.map O.X.map)
      ∙ cong (_∘∙ O.X.map) (sym L.forward-square)
      ∙ ∘∙-assoc L.smash-map l O.X.map)
    ∙ sym (∘∙-assoc after L.smash-map (l ∘∙ O.X.map))
    ∙ cong (_∘∙ (l ∘∙ O.X.map)) (⋀comm-sq (idfun∙ (cofib∙ (g .fst))) f)
    ∙ ∘∙-assoc smash before (l ∘∙ O.X.map)
