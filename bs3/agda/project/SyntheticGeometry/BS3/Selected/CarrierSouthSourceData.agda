{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SyntheticGeometry.BS3.Selected.CarrierSouthSourceData where

-- A concrete south-pole source normalization.  The arbitrary complete
-- source-panel comparison is identified with this explicit map/read/rebase
-- path before mapping into the target sphere.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.Path
open import Cubical.Foundations.Transport
open import Cubical.Data.Sigma
open import Cubical.Data.Bool using (Bool; true; false; not)
import Cubical.HITs.Join as J
import Cubical.HITs.Susp as S
import SyntheticGeometry.BS3.Selected.SignedCarrierMotion as Signed
import SyntheticGeometry.BS3.Selected.CarrierCommonCapData as Common
import SyntheticGeometry.BS3.Selected.CarrierRelativePanel as Circle
import SyntheticGeometry.BS3.Selected.CarrierColumns as Columns
import SyntheticGeometry.BS3.Selected.CarrierLongitude as Longitude
import SyntheticGeometry.BS3.Selected.OuterColumns as O
import SyntheticGeometry.BS3.Selected.SquareRebaseNaturality as Rebase
import SyntheticGeometry.BS3.Selected.SquareEdges as E
import SyntheticGeometry.BS3.Selected.TwoPoleCapSquares as Squares
import SyntheticGeometry.BS3.Selected.TwoPoleCaps as T
import SyntheticGeometry.BS3.Selected.RelativeSquareMap as R

module Source (input : Signed.Info not) where
  module C = Common.CircleSource input
  module P = C.P
  module Q = Circle.Source input
  module D = Columns.Draw Bool not (input .fst)
  core = P.Draw.core
  leg-mark = C.Existing.leg-mark

  SourceSquare : Type₀
  SourceSquare = R.Oriented (P.leg S.north) (P.leg S.south) (P.leg S.south) (P.leg S.north)

  private
    same-mark : {p q : P.n ≡ P.s} (u v : p ≡ q) → u ≡ v
    same-mark = isContr→isProp (isContr→isContrPath P.paths-contractible _ _)
    incoming = cong sym (O.pair-map core (J.push false true) (J.push true true))

  circle-to-section :
    E.mapped core (leg-mark true) (leg-mark false) (leg-mark false) (leg-mark true)
      (Q.circle-native false) ≡ P.panel .fst S.south
  circle-to-section = Rebase.image core Q.north-mark Q.south-mark refl (Q.reflected-mark false)
    (leg-mark true) (leg-mark false) (leg-mark false) (leg-mark true)
    refl refl (leg-mark false) incoming
    P.north-mark P.south-mark refl (P.reflected-mark S.south)
    (same-mark _ _) (same-mark _ _)
    (sym (lUnit (leg-mark false)) ∙ rUnit (leg-mark false)) (same-mark _ _)
    (Longitude.read (D.circle-column false) true false)
    (P.raw S.south)
    (fromPathP (Longitude.read-map core (D.circle-column false) true false))

  comparison : P.panel .fst S.south ≡ C.caps .snd .fst
  comparison = sym circle-to-section
    ∙ sym (Squares.south-action core leg-mark C.circle-caps)

