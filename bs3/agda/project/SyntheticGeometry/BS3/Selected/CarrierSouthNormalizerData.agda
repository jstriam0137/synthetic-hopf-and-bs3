{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SyntheticGeometry.BS3.Selected.CarrierSouthNormalizerData where

-- The literal south circle-to-section normalizer, including the chosen
-- outgoing unit face and all three source-contractibility comparisons.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.HLevels
open import Cubical.Data.Bool using (true; false; not)
import Cubical.HITs.Join as J
import Cubical.HITs.Susp as S
import SyntheticGeometry.BS3.Selected.SignedCarrierMotion as Signed
import SyntheticGeometry.BS3.Selected.CarrierSouthSourceData as South
import SyntheticGeometry.BS3.Selected.CarrierLongitude as Longitude
import SyntheticGeometry.BS3.Selected.OuterColumns as O
import SyntheticGeometry.BS3.Selected.SquareRebaseInterchangeImage as Rebase

module Source (input : Signed.Info not) where
  module Src = South.Source input
  module P = Src.P
  module C = Src.Q
  core = Src.core
  leg-mark = Src.leg-mark

  same-mark : {p q : P.n ≡ P.s} (u v : p ≡ q) → u ≡ v
  same-mark = isContr→isProp (isContr→isContrPath P.paths-contractible _ _)
  incoming = cong sym (O.pair-map core (J.push false true) (J.push true true))

  module Image = Rebase.Quad core C.north-mark C.south-mark refl (C.reflected-mark false)
    (leg-mark true) (leg-mark false) (leg-mark false) (leg-mark true)
    refl refl (leg-mark false) incoming
    P.north-mark P.south-mark refl (P.reflected-mark S.south)
    (same-mark _ _) (same-mark _ _)
    (sym (lUnit (leg-mark false)) ∙ rUnit (leg-mark false)) (same-mark _ _)
    (Longitude.read (Src.D.circle-column false) true false) (P.raw S.south)
    (fromPathP (Longitude.read-map core (Src.D.circle-column false) true false))

  exact : Image.calculation ≡ Src.circle-to-section
  exact = Image.exact
