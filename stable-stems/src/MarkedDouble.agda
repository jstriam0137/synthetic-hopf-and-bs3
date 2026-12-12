{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module MarkedDouble where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed using (Pointed; _≃∙_)
open import Cubical.HITs.Sn.Base using (S₊; S₊∙)
open import Cubical.HITs.Sn.Properties using (sphereConnected)
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.Homotopy.Connected using (isConnectedSubtr)
import SyntheticGeometry.BS3.LoopMultiplication as L
import SyntheticGeometry.BS3.OctonionicHopf as O
import MarkedPlane as H
import NormalizedAction as N

module At {ℓ : Level} (B : Pointed ℓ) (e : S₊∙ 3 ≃∙ Ω B) where
  private
    m = L.multiply B (S₊∙ 3) e
    l = L.unit-left B (S₊∙ 3) e
    r = L.unit-right B (S₊∙ 3) e
    product = L.preserves B (S₊∙ 3) e

  module Geometry = H.On (S₊∙ 3) B e m l r
    (isConnectedSubtr 2 2 (sphereConnected 3)) product
  module Action = N.On (S₊∙ 3) B e m l r
    (isConnectedSubtr 2 2 (sphereConnected 3)) product
  module M = Geometry.CellData.M using (plane-associator; plane-charts)
  module C = Geometry.CellData.C using (plane-associator; plane-charts)

  Associator : Type₀
  Associator = (x y z : S₊ 3) → m x (m y z) ≡ m (m x y) z

  module Double (a : Associator) = O.Construction B e m l r product
    (λ x y z → sym (a x y z)) using (octonion-product; Family; projection; total)

  module Projective = Double M.plane-associator
  module Clutching = Double C.plane-associator
  module Meridian = Double (Action.N.normalize Action.action)
  module Loops = O.FromLoops B e using (projection)
  canonical : Associator
  canonical = L.associator B (S₊∙ 3) e

  abstract
    multiplication-path : Projective.octonion-product ≡ Clutching.octonion-product
    multiplication-path i = Double.octonion-product (Geometry.associator-path i)

    family-path : Projective.Family ≡ Clutching.Family
    family-path i = Double.Family (Geometry.associator-path i)

    projection-path : Projective.projection ≡ Clutching.projection
    projection-path i = Double.projection (Geometry.associator-path i)

    action-path : Projective.projection ≡ Meridian.projection
    action-path i = Double.projection (Action.normalized i)

    compare : Action.N.Left canonical → Action.N.Middle canonical →
      Action.action ≡ canonical → Projective.projection ≡ Loops.projection
    compare left middle q i =
      Double.projection (Action.identify canonical left middle q i)
