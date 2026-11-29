{-# OPTIONS --safe --cubical --guardedness #-}
module SyntheticGeometry.BS3.Selected.ContractiblePanels where

-- Uniqueness is used only before mapping from the actual contractible
-- carrier.  It includes the whole section and both endpoint caps.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Data.Sigma
import Cubical.HITs.Susp as S
import SyntheticGeometry.BS3.Selected.RelativeSquareMap as R
import SyntheticGeometry.BS3.Selected.ConeReader as Reader
open import SyntheticGeometry.BS3.Selected.BRLongitudeHemisphere using (Interval; mirror)

private variable ℓ : Level

panels-contractible : {X : Type ℓ} → isContr X → (z : Reader.Observation X)
  → isContr (Reader.Panels z)
panels-contractible c (n , s , leg) = isContrΣ (isContrΠ square-contr) λ f → isContrΣ
  (isContr→isContrPath (square-contr S.north) (f S.north) (R.vertical (leg S.north) (leg S.south)))
  λ _ → isContr→isContrPath (square-contr S.south) (f S.south) (R.horizontal (leg S.north) (leg S.south))
  where
  square-contr : (i : Interval)
    → isContr (R.Oriented (leg S.north) (leg S.south) (leg i) (leg (mirror i)))
  square-contr i = isOfHLevelPathP 0 (isContr→isContrPath c _ _) _ _
