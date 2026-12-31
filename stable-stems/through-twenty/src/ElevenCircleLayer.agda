{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module ElevenCircleLayer where

-- The two final pairs of the 22-skeleton and its readback on S³.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.Homotopy.Group.Base using (π'Gr; π'-comm)
open import Cubical.Algebra.Group.Morphisms using (GroupEquiv)
open import MooreUnitLayers using (module Pair)
open import ElevenIncidence using (Model; module On)
import TenIncidence as Ten
import NineIncidence as Nine
import FourteenCircleLayer as L
import FourteenThirdCircle as J
import CircleReadback

G = π'Gr 21 (S₊∙ 3)
comm = π'-comm 20 {A = S₊∙ 3}

module At (s : Model) where
  open Model s using (previous; a₂₁; pointed)
  open Ten.Model previous using (a₁₉; a₂₀)
  t = Ten.Model.previous previous
  a₁₈ = Nine.Model.a₁₈ t
  module A = J.On t
  module A₁₀ = L.Pair 14 a₁₈ a₁₉ A.A₉.next
  module A₁₁ = L.Pair 16 a₂₀ a₂₁ A₁₀.next
  module B₁₀ = Pair 14 9 a₁₈ a₁₉ (Ten.Model.pointed previous)
  module B₁₁ = Pair 16 10 a₂₀ a₂₁ pointed
  X = On.X s
  abstract
    read : (x : X) → GroupEquiv (π'Gr 20 (X , x)) G
    read x = CircleReadback.On.equivalence 17 (X , x) (On.read s) (On.connected s)
