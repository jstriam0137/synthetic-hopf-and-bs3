{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SyntheticGeometry.BS3.Selected.CarrierSourceCaps where

-- A complete source panel with both endpoint sections and caps explicitly
-- supported on the common equatorial circle.  All uniqueness arguments
-- occur in the actual contractible source carrier, before any sphere map.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Data.Sigma
open import Cubical.Data.Bool using (Bool; true; false; not)
open import Cubical.Data.Unit using (tt)
import Cubical.HITs.Join as J
import Cubical.HITs.Susp as S
import SyntheticGeometry.BS3.Selected.SignedCarrierMotion as Signed
import SyntheticGeometry.BS3.Selected.CarrierPanel as Panel
import SyntheticGeometry.BS3.Selected.CarrierRelativePanel as Relative
import SyntheticGeometry.BS3.Selected.ContractiblePanels as Contractible
import SyntheticGeometry.BS3.Selected.OuterColumns as O
import SyntheticGeometry.BS3.Selected.RelativeSquareMap as R
import SyntheticGeometry.BS3.Selected.SquareEdges as E
import SyntheticGeometry.BS3.Selected.ConeReader as Reader
open import SyntheticGeometry.BS3.Selected.BRLongitudeHemisphere using (Interval; mirror)

module Source (input : Signed.Info not) where
  module P = Panel.Motion input
  module Circle = Relative.Source input
  core = P.Draw.core

  leg-mark : (b : Bool) → cong core (Circle.leg b)
    ≡ O.pair (P.Draw.local-edge true (J.inl b)) (P.Draw.local-edge false (J.inl b))
  leg-mark b = O.pair-map core (J.push true b) (J.push false b)

  circle-image : (b : Bool) → R.Oriented (P.leg S.north) (P.leg S.south)
    (O.pair (P.Draw.local-edge true (J.inl b)) (P.Draw.local-edge false (J.inl b)))
    (O.pair (P.Draw.local-edge true (J.inl (not b))) (P.Draw.local-edge false (J.inl (not b))))
  circle-image b = E.mapped core (leg-mark true) (leg-mark false)
    (leg-mark b) (leg-mark (not b)) (Circle.circle-native b)

  image-north : circle-image true ≡ R.vertical (P.leg S.north) (P.leg S.south)
  image-north = cong (E.change (leg-mark true) (leg-mark false) (leg-mark true) (leg-mark false))
      (cong (R.map-square core) Circle.north-cap
        ∙ R.Mapping.vertical-cap core (Circle.leg true) (Circle.leg false))
    ∙ R.Labels.change-vertical (λ p → p) (leg-mark true) (leg-mark false)

  image-south : circle-image false ≡ R.horizontal (P.leg S.north) (P.leg S.south)
  image-south = cong (E.change (leg-mark true) (leg-mark false) (leg-mark false) (leg-mark true))
      (cong (R.map-square core) Circle.south-cap
        ∙ R.Mapping.horizontal-cap core (Circle.leg true) (Circle.leg false))
    ∙ R.Labels.change-horizontal (λ p → p) (leg-mark true) (leg-mark false)

  section : (i : Interval) → R.Oriented (P.leg S.north) (P.leg S.south)
    (P.leg i) (P.leg (mirror i))
  section S.north = circle-image true
  section S.south = circle-image false
  section (S.merid tt i) = isProp→PathP
    (λ i → isContr→isProp (P.squares-contractible (S.merid tt i)))
    (circle-image true) (circle-image false) i

  panel : Reader.Panels (P.n , P.s , P.leg)
  panel = section , image-north , image-south

  complete-source-comparison : P.panel ≡ panel
  complete-source-comparison = isContr→isProp
    (Contractible.panels-contractible P.Draw.carrier-contractible (P.n , P.s , P.leg))
    P.panel panel

  at-north : PathP (λ t → complete-source-comparison t .fst S.north
      ≡ R.vertical (P.leg S.north) (P.leg S.south))
      (P.panel .snd .fst) image-north
  at-north t = complete-source-comparison t .snd .fst

  at-south : PathP (λ t → complete-source-comparison t .fst S.south
      ≡ R.horizontal (P.leg S.north) (P.leg S.south))
      (P.panel .snd .snd) image-south
  at-south t = complete-source-comparison t .snd .snd

