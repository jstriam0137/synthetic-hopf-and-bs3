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

    module EmptyStage (height : ℕ) (Previous : Region → Type ℓ → Type ℓ)
      (restrict : RestrictionOf Previous) (constant : ConstantsOf Previous) where

      private module W = CellAt height Previous restrict constant
      abstract
        step : {Full : Type ℓ} (view : Full ≃ Σ (Previous U X) (W.Layer U {X = X})) →
          isContr (Previous U X) → isContr Full
        step view lowerContr = isOfHLevelRespectEquiv 0 (invEquiv view)
          (isContrΣ lowerContr (λ s → isContrΠ λ p → isContrΠ λ r →
            isContrΠ λ u → Empty.rec (vacant p (u p (reflexive p)))))

    abstract
      empty1 : isContr (Cochain1 U X)
      empty1 = EmptyStage.step 0 Cochain0 res0 const0 (cochainView1 {X = X} U) empty0
      empty2 : isContr (Cochain2 U X)
      empty2 = EmptyStage.step 1 Cochain1 res1 const1 (cochainView2 {X = X} U) empty1
      empty3 : isContr (Cochain3 U X)
      empty3 = EmptyStage.step 2 Cochain2 res2 const2 (cochainView3 {X = X} U) empty2
      empty4 : isContr (Cochain4 U X)
      empty4 = EmptyStage.step 3 Cochain3 res3 const3 (cochainView4 {X = X} U) empty3
      empty5 : isContr (Cochain5 U X)
      empty5 = EmptyStage.step 4 Cochain4 res4 const4 (cochainView5 {X = X} U) empty4
      empty6 : isContr (Cochain6 U X)
      empty6 = EmptyStage.step 5 Cochain5 res5 const5 (cochainView6 {X = X} U) empty5
      empty7 : isContr (Cochain7 U X)
      empty7 = EmptyStage.step 6 Cochain6 res6 const6 (cochainView7 {X = X} U) empty6
      empty8 : isContr (Cochain8 U X)
      empty8 = EmptyStage.step 7 Cochain7 res7 const7 (cochainView8 {X = X} U) empty7
      empty9 : isContr (Cochain9 U X)
      empty9 = EmptyStage.step 8 Cochain8 res8 const8 (cochainView9 {X = X} U) empty8
      empty10 : isContr (Cochain10 U X)
      empty10 = EmptyStage.step 9 Cochain9 res9 const9 (cochainView10 {X = X} U) empty9
      empty11 : isContr (Cochain11 U X)
      empty11 = EmptyStage.step 10 Cochain10 res10 const10 (cochainView11 {X = X} U) empty10
      empty12 : isContr (Cochain12 U X)
      empty12 = EmptyStage.step 11 Cochain11 res11 const11 (cochainView12 {X = X} U) empty11
      empty13 : isContr (Cochain13 U X)
      empty13 = EmptyStage.step 12 Cochain12 res12 const12 (cochainView13 {X = X} U) empty12
      empty14 : isContr (Cochain14 U X)
      empty14 = EmptyStage.step 13 Cochain13 res13 const13 (cochainView14 {X = X} U) empty13
      empty15 : isContr (Cochain15 U X)
      empty15 = EmptyStage.step 14 Cochain14 res14 const14 (cochainView15 {X = X} U) empty14
      empty16 : isContr (Cochain16 U X)
      empty16 = EmptyStage.step 15 Cochain15 res15 const15 (cochainView16 {X = X} U) empty15
      empty17 : isContr (Cochain17 U X)
      empty17 = EmptyStage.step 16 Cochain16 res16 const16 (cochainView17 {X = X} U) empty16
