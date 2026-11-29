{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SyntheticGeometry.BS3.FiniteExtensions.ClassifyingRestriction where

-- Classifying maps are genuinely three-connected, without an
-- asphericity claim about the source.  This is enough to detect equality
-- of classes into two-types, and to retain the nonzero integral sign
-- class on the actual projective plane.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Pointed
open import Cubical.Data.Sigma
import Cubical.Data.Empty as Empty
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as PT
import Cubical.HITs.Truncation as Tr
import Cubical.HITs.EilenbergMacLane1 as EM
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.Group.Base using (πGr)
open import Cubical.Algebra.Group.Base
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.Instances.Bool using (BoolGroup)
open import SyntheticGeometry.ConnectedCover using (truncation-unit-connected)
import SyntheticGeometry.Cellular.LowerOrbit.Classes as ClassValues
import SyntheticGeometry.BS3.FiniteExtensions.ChartClassifier as C
import SyntheticGeometry.BS3.LowerGeometry.UniversalDoubleClass as Universal
import SyntheticGeometry.BS3.LowerGeometry.SpinKernel as Integral

private
  variable ℓX ℓB ℓZ ℓG : Level

module Restriction {X : Type ℓX} {B : Type ℓB}
  (p : X → B) (connected : isConnectedFun 3 p)
  (Z : Type ℓZ) (level-Z : isOfHLevel 4 Z) where

  reflect : (f g : B → Z) → ((x : X) → f (p x) ≡ g (p x))
    → (b : B) → f b ≡ g b
  reflect f g = invEq ((λ h x → h (p x)) ,
    elim.isEquivPrecompose p 3 (λ b → (f b ≡ g b) , level-Z _ _) connected)

  pull : ST.∥ (B → Z) ∥₂ → ST.∥ (X → Z) ∥₂
  pull = ST.map (λ f x → f (p x))

  injective : (a b : ST.∥ (B → Z) ∥₂) → pull a ≡ pull b → a ≡ b
  injective = ST.elim2
    (λ a b → isSetΠ (λ _ → isProp→isSet (ST.squash₂ a b)))
    (λ f g same → PT.rec (ST.squash₂ ST.∣ f ∣₂ ST.∣ g ∣₂)
      (λ h → cong ST.∣_∣₂ (funExt (reflect f g (funExt⁻ h))))
      (ClassValues.class-path same))

module Classifier (X : Pointed ℓX) (connected : isConnected 2 (typ X))
  {G : Group ℓG} (chart : GroupIso (πGr 0 X) G) where
  private
    module Model = C.Classifier X connected chart using (classify; one-type-equivalence)
  classify-connected : isConnectedFun 3 (Model.classify .fst)
  classify-connected = isConnectedComp (Model.one-type-equivalence .fst)
    (Tr.∣_∣ₕ {n = 3}) 3
    (isEquiv→isConnected (Model.one-type-equivalence .fst) (Model.one-type-equivalence .snd) 3)
    (truncation-unit-connected 3)

  module Classes (Z : Type ℓZ) (level-Z : isOfHLevel 4 Z) where
    open Restriction (Model.classify .fst) classify-connected Z level-Z public
      using (reflect; pull; injective)

module Sign (X : Pointed ℓX) (connected : isConnected 2 (typ X))
  (chart : GroupIso (πGr 0 X) BoolGroup) where
  private
    module Model = C.Classifier X connected chart using (classify)
    module Detect = Classifier.Classes X connected chart Integral.K Integral.K-level
      using (reflect)
  pulled : typ X → Integral.K
  pulled x = Universal.universal (Model.classify .fst x)

  nonzero : ((x : typ X) → Integral.point ≡ pulled x) → Empty.⊥
  nonzero h = Universal.nonzero (Detect.reflect (λ _ → Integral.point) Universal.universal h)
