{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SyntheticGeometry.BS3.Selected.CarrierNorthSourceData where

-- Concrete north-pole reduction.  The arbitrary complete source-panel
-- comparison is replaced by the exact circle normalizer image before
-- applying the hemisphere chart.  No target path space is truncated.
open import Cubical.Foundations.Prelude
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
import SyntheticGeometry.BS3.Selected.CarrierPanel as Panel
import SyntheticGeometry.BS3.Selected.CarrierCommonCapData as Common
import SyntheticGeometry.BS3.Selected.CarrierLongitude as Longitude
import SyntheticGeometry.BS3.Selected.OuterColumns as O
import SyntheticGeometry.BS3.Selected.RelativeSquareMap as R
import SyntheticGeometry.BS3.Selected.SquareEdges as E
import SyntheticGeometry.BS3.Selected.SquareRebaseNaturality as Rebase
import SyntheticGeometry.BS3.Selected.TwoPoleCaps as T
import SyntheticGeometry.BS3.Selected.TwoPoleCapSquares as Squares

module Source (input : Signed.Info not) where
  module P = Panel.Motion input
  module CommonSource = Common.CircleSource input
  module C = CommonSource.C
  module D = C.D
  core = P.Draw.core
  leg-mark = CommonSource.Existing.leg-mark

  SourceSquare : Type₀
  SourceSquare = R.Oriented (P.leg S.north) (P.leg S.south)
    (P.leg S.north) (P.leg S.south)

  private
    edge-prop : {p q : P.n ≡ P.s} → isProp (p ≡ q)
    edge-prop {p} {q} = isContr→isProp
      (isContr→isContrPath P.paths-contractible p q)

    incoming : cong core (sym (O.pair (J.push false false) (J.push true false)))
      ≡ sym (P.incoming S.north)
    incoming = cong sym (O.pair-map core (J.push false false) (J.push true false))

  circle-image : E.mapped core (leg-mark true) (leg-mark false)
      (leg-mark true) (leg-mark false) (C.circle-native true)
    ≡ P.panel .fst S.north
  circle-image = Rebase.image core C.north-mark C.south-mark refl (C.reflected-mark true)
    (leg-mark true) (leg-mark false) (leg-mark true) (leg-mark false)
    refl refl (leg-mark true) incoming
    P.north-mark P.south-mark refl (P.reflected-mark S.north)
    (edge-prop _ _) (edge-prop _ _) (edge-prop _ _) (edge-prop _ _)
    (Longitude.read (D.circle-column true) true false) (P.raw S.north)
    (fromPathP (Longitude.read-map core (D.circle-column true) true false))

  source-to-caps : P.panel .fst S.north ≡ CommonSource.caps .fst .fst
  source-to-caps = sym circle-image
    ∙ sym (Squares.north-action core leg-mark CommonSource.circle-caps)

