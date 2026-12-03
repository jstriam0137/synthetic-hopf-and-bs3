{-# OPTIONS --safe --cubical #-}
module Hopf.Cochains.BoundedEmptySections where

-- Every field of a cochain over an empty region has an empty certificate
-- index.  This contracts complete cochains without choosing a target point.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.HLevels
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Data.Unit using (isContrUnit*)
open import Cubical.Data.Sigma
import Cubical.Data.Empty as Empty
import Hopf.Cochains.BoundedCochains as Cochains
import Hopf.Cochains.BoundedViews as Views

module Construction {ℓ : Level}
  (Cell : Type ℓ) (proper inclusive : Cell → Cell → Type ℓ)
  (weaken : {p q : Cell} → proper p q → inclusive p q)
  (reflexive : (p : Cell) → inclusive p p)
  (rank : Cell → ℕ) where

  module C = Cochains.Construction Cell proper inclusive weaken rank
  module V = Views.Construction Cell proper inclusive weaken rank
  open C
  open V

  module EmptyRegion (U : Region)
    (vacant : (p : Cell) → U p → Empty.⊥) (X : Type ℓ) where

    abstract
      empty0 : isContr (Cochain0 U X)
      empty0 = isContrUnit*

    abstract
      empty1 : isContr (Cochain1 U X)
      empty1 = isOfHLevelRespectEquiv 0
        (invEquiv (cochainView1 {X = X} U))
        (isContrΣ empty0 (λ s → isContrΠ λ p → isContrΠ λ r →
          isContrΠ λ u → Empty.rec (vacant p (u p (reflexive p)))))

    abstract
      empty2 : isContr (Cochain2 U X)
      empty2 = isOfHLevelRespectEquiv 0
        (invEquiv (cochainView2 {X = X} U))
        (isContrΣ empty1 (λ s → isContrΠ λ p → isContrΠ λ r →
          isContrΠ λ u → Empty.rec (vacant p (u p (reflexive p)))))

    abstract
      empty3 : isContr (Cochain3 U X)
      empty3 = isOfHLevelRespectEquiv 0
        (invEquiv (cochainView3 {X = X} U))
        (isContrΣ empty2 (λ s → isContrΠ λ p → isContrΠ λ r →
          isContrΠ λ u → Empty.rec (vacant p (u p (reflexive p)))))

    abstract
      empty4 : isContr (Cochain4 U X)
      empty4 = isOfHLevelRespectEquiv 0
        (invEquiv (cochainView4 {X = X} U))
        (isContrΣ empty3 (λ s → isContrΠ λ p → isContrΠ λ r →
          isContrΠ λ u → Empty.rec (vacant p (u p (reflexive p)))))

    abstract
      empty5 : isContr (Cochain5 U X)
      empty5 = isOfHLevelRespectEquiv 0
        (invEquiv (cochainView5 {X = X} U))
        (isContrΣ empty4 (λ s → isContrΠ λ p → isContrΠ λ r →
          isContrΠ λ u → Empty.rec (vacant p (u p (reflexive p)))))

    abstract
      empty6 : isContr (Cochain6 U X)
      empty6 = isOfHLevelRespectEquiv 0
        (invEquiv (cochainView6 {X = X} U))
        (isContrΣ empty5 (λ s → isContrΠ λ p → isContrΠ λ r →
          isContrΠ λ u → Empty.rec (vacant p (u p (reflexive p)))))

    abstract
      empty7 : isContr (Cochain7 U X)
      empty7 = isOfHLevelRespectEquiv 0
        (invEquiv (cochainView7 {X = X} U))
        (isContrΣ empty6 (λ s → isContrΠ λ p → isContrΠ λ r →
          isContrΠ λ u → Empty.rec (vacant p (u p (reflexive p)))))

    abstract
      empty8 : isContr (Cochain8 U X)
      empty8 = isOfHLevelRespectEquiv 0
        (invEquiv (cochainView8 {X = X} U))
        (isContrΣ empty7 (λ s → isContrΠ λ p → isContrΠ λ r →
          isContrΠ λ u → Empty.rec (vacant p (u p (reflexive p)))))

    abstract
      empty9 : isContr (Cochain9 U X)
      empty9 = isOfHLevelRespectEquiv 0
        (invEquiv (cochainView9 {X = X} U))
        (isContrΣ empty8 (λ s → isContrΠ λ p → isContrΠ λ r →
          isContrΠ λ u → Empty.rec (vacant p (u p (reflexive p)))))

    abstract
      empty10 : isContr (Cochain10 U X)
      empty10 = isOfHLevelRespectEquiv 0
        (invEquiv (cochainView10 {X = X} U))
        (isContrΣ empty9 (λ s → isContrΠ λ p → isContrΠ λ r →
          isContrΠ λ u → Empty.rec (vacant p (u p (reflexive p)))))

    abstract
      empty11 : isContr (Cochain11 U X)
      empty11 = isOfHLevelRespectEquiv 0
        (invEquiv (cochainView11 {X = X} U))
        (isContrΣ empty10 (λ s → isContrΠ λ p → isContrΠ λ r →
          isContrΠ λ u → Empty.rec (vacant p (u p (reflexive p)))))

    abstract
      empty12 : isContr (Cochain12 U X)
      empty12 = isOfHLevelRespectEquiv 0
        (invEquiv (cochainView12 {X = X} U))
        (isContrΣ empty11 (λ s → isContrΠ λ p → isContrΠ λ r →
          isContrΠ λ u → Empty.rec (vacant p (u p (reflexive p)))))

    abstract
      empty13 : isContr (Cochain13 U X)
      empty13 = isOfHLevelRespectEquiv 0
        (invEquiv (cochainView13 {X = X} U))
        (isContrΣ empty12 (λ s → isContrΠ λ p → isContrΠ λ r →
          isContrΠ λ u → Empty.rec (vacant p (u p (reflexive p)))))

    abstract
      empty14 : isContr (Cochain14 U X)
      empty14 = isOfHLevelRespectEquiv 0
        (invEquiv (cochainView14 {X = X} U))
        (isContrΣ empty13 (λ s → isContrΠ λ p → isContrΠ λ r →
          isContrΠ λ u → Empty.rec (vacant p (u p (reflexive p)))))

    abstract
      empty15 : isContr (Cochain15 U X)
      empty15 = isOfHLevelRespectEquiv 0
        (invEquiv (cochainView15 {X = X} U))
        (isContrΣ empty14 (λ s → isContrΠ λ p → isContrΠ λ r →
          isContrΠ λ u → Empty.rec (vacant p (u p (reflexive p)))))

    abstract
      empty16 : isContr (Cochain16 U X)
      empty16 = isOfHLevelRespectEquiv 0
        (invEquiv (cochainView16 {X = X} U))
        (isContrΣ empty15 (λ s → isContrΠ λ p → isContrΠ λ r →
          isContrΠ λ u → Empty.rec (vacant p (u p (reflexive p)))))

    abstract
      empty17 : isContr (Cochain17 U X)
      empty17 = isOfHLevelRespectEquiv 0
        (invEquiv (cochainView17 {X = X} U))
        (isContrΣ empty16 (λ s → isContrΠ λ p → isContrΠ λ r →
          isContrΠ λ u → Empty.rec (vacant p (u p (reflexive p)))))

