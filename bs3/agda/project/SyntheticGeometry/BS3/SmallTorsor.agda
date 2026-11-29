{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SyntheticGeometry.BS3.SmallTorsor where

-- A concrete same-universe EM1 presentation of the labelled-operation
-- torsor universe.  The comparison uses the actual carrier-transport
-- loop reader, so it introduces no resizing principle.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Pointed.Base
open import Cubical.Algebra.Group.Base
import Cubical.HITs.EilenbergMacLane1 as EM
import SyntheticGeometry.BS3.TorsorCoordinates as T
import SyntheticGeometry.BS3.TorsorFundamentalGroup as Reader
import SyntheticGeometry.Cellular.EMRecognition as Recognition

module Presentation {ℓ : Level} (G : Group ℓ) where
  private
    module Torsor = T.Torsors G
    module Read = Reader.Reader G
    module Group = GroupStr (G .snd)
    read-equiv : (Torsor.origin ≡ Torsor.origin) ≃ G .fst
    read-equiv = Read.read , subst isEquiv (funExt Read.carried) (Torsor.torsor-loops .snd)
    loops : G .fst ≃ (Torsor.origin ≡ Torsor.origin)
    loops = invEquiv read-equiv
    multiply : (g h : G .fst)
      → loops .fst (Group._·_ g h) ≡ loops .fst g ∙ loops .fst h
    multiply g h = isoFunInjective (equivToIso read-equiv) _ _
      (secEq read-equiv (Group._·_ g h)
        ∙ cong₂ Group._·_ (sym (secEq read-equiv g)) (sym (secEq read-equiv h))
        ∙ sym (Read.read-product (loops .fst g) (loops .fst h)))
    module Model = Recognition.GroupoidModel G Torsor.Torsor∙
      Torsor.torsors-connected Torsor.torsors-groupoid loops multiply
      using (equivalence)

  Small : Type ℓ
  Small = EM.EM₁ G
  abstract
    coordinates : (Small , EM.embase) ≃∙ Torsor.Torsor∙
    coordinates = Model.equivalence
