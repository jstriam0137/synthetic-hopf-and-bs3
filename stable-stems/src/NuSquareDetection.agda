{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module NuSquareDetection where

-- Work with literal suspensions for the two Thom witnesses. Only the
-- first suspension needs normalization to compare with the named square.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Foundations.Pointed
open import Cubical.Data.Empty using (⊥; isProp⊥)
open import Cubical.Data.Nat.Order using (≤-refl)
open import Cubical.HITs.Sn.Base using (S₊; S₊∙)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as PT
open import Cubical.Homotopy.Group.Base using (1π')
open import Cubical.Relation.Nullary using (¬_)
open import CayleyDicksonNuSquare using (ν²)
import CayleyDicksonPointedProjection as Hopf
import StemThree.SphereThomSqFour as Thom
import StemSeven.EtaPre as Pre
import ConventionalSquare as Composite
import HopfInvariantOne.Geometry.IteratedTopSquare as Iter
import ThreeCellSquare
open import SquareAdem using (sq44)

private
  h = Hopf.projection-pointed
  module U = Hopf.Q.Hopf.Uniform
  module S = Iter.SphereMap 6 3 (fst h)
  module W = S.Square 4 4 ≤-refl (Thom.Family.witness U.family U.northChart U.totalEquiv)
  module T = ThreeCellSquare.Test (S.pointed 3) (S.pointed 6)
    (W.persists 4) (W.persists 7)

  composite : S₊ 14 → S₊ 8
  composite a = S.iter 4 (S.iter 7 a)

  normalized : composite ≡ fst ν²
  normalized i = fst (Composite.For.composite (fst (Pre.With.to-normal h i)))

  exclude : ν² ≡ const∙ (S₊∙ 14) (S₊∙ 8) → ⊥
  exclude p = T.Extension.impossible (funExt⁻ (normalized ∙ cong fst p)) sq44

abstract
  nonzero : ¬ (ST.∣ ν² ∣₂ ≡ (1π' 14 {A = S₊∙ 8}))
  nonzero p = PT.rec isProp⊥ exclude (Iso.fun ST.PathIdTrunc₀Iso p)
