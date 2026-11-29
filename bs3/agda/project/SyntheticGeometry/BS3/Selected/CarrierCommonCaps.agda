{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SyntheticGeometry.BS3.Selected.CarrierCommonCaps where

-- The complete endpoint data of the induced carrier reading are compared
-- with one common circle image.  The comparison retains each square and
-- its cap path; it does not identify cap paths over a fixed square until
-- its square projection has been bound to the native relative image.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Data.Sigma
open import Cubical.Data.Bool using (Bool; true; false; not)
open import Cubical.Data.Unit using (tt)
import Cubical.HITs.Join as J
import Cubical.HITs.Susp as S
import SyntheticGeometry.BS3.Selected.SignedCarrierMotion as Signed
import SyntheticGeometry.BS3.Selected.CarrierPanel as Panel
import SyntheticGeometry.BS3.Selected.CarrierCommonCapData as Fixed
import SyntheticGeometry.BS3.Selected.CarrierSourceCaps as SourceCaps
import SyntheticGeometry.BS3.Selected.CarrierRelativePanel as Circle
import SyntheticGeometry.BS3.Selected.ProjectiveSweep as Sweep
import SyntheticGeometry.BS3.Selected.ContractiblePanels as Contractible
import SyntheticGeometry.BS3.Selected.CarrierInducedReading as Induced
import SyntheticGeometry.BS3.Selected.CarrierOutgoingSolutions as Solutions
import SyntheticGeometry.BS3.Selected.OuterColumns as O
import SyntheticGeometry.BS3.Selected.EulerUniformSquare as U
import SyntheticGeometry.BS3.Selected.TwoPoleCaps as T
import SyntheticGeometry.BS3.Selected.ConeReader as Reader
import SyntheticGeometry.BS3.Selected.RelativeSquareMap as R
open import SyntheticGeometry.BS3.Selected.BRLongitudeHemisphere using (Interval; mirror)

module CircleSource (input : Signed.Info not) where
  open Fixed.CircleSource input public

  section : (i : Interval) → R.Oriented (P.leg S.north) (P.leg S.south)
    (P.leg i) (P.leg (mirror i))
  section S.north = caps .fst .fst
  section S.south = caps .snd .fst
  section (S.merid tt i) = isProp→PathP
    (λ i → isContr→isProp (P.squares-contractible (S.merid tt i)))
    (caps .fst .fst) (caps .snd .fst) i

  panel : Reader.Panels observation
  panel = section , caps .fst .snd , caps .snd .snd

  complete-source : P.panel ≡ panel
  complete-source = isContr→isProp
    (Contractible.panels-contractible P.Draw.carrier-contractible observation) P.panel panel

  complete-caps : T.extract {z = observation} P.panel ≡ caps
  complete-caps = cong (T.extract {z = observation}) complete-source

module Common (input : Signed.Info not) (A B : Type₀) (e : A ≃ B) where
  module Source = CircleSource input
  open Fixed.Common input A B e public hiding (module Source)

module Reading (input : Signed.Info not) (A B : Type₀) (e : A ≃ B) (k : B) where
  module Source = CircleSource input
  module Target = Common input A B e
  module Original = Source.P.Chart A B e k
  module I = Induced.Reading input A B e k
  module Solved = Solutions.Reading input A B e k using (gauge)
  f = Original.map

  marking : T.post f (T.boundary Source.observation) ≡ Target.boundary
  marking t = S.north , S.south , I.reads S.north t , I.reads S.south t

  core-leg : Bool → Source.P.n ≡ Source.P.s
  core-leg b = O.pair (Source.P.Draw.local-edge true (J.inl b))
    (Source.P.Draw.local-edge false (J.inl b))
  core-read : (b : Bool) → cong f (core-leg b) ≡ Target.leg b
  core-read true = I.reads S.north
  core-read false = I.reads S.south
  core-mapped : (b : Bool) → cong Target.map (Source.C.leg b) ≡ cong f (core-leg b)
  core-mapped b = cong (cong f) (Source.Existing.leg-mark b)

  -- One shared pair, chosen against each exact complete target-reader H.
  -- Both gauges reconstruct the full marking comparison below.
  core-gauge : (b : Bool) → core-mapped b ∙ core-read b ≡ Target.reads b
  core-gauge true = Solved.gauge true
  core-gauge false = Solved.gauge false

  marking-comparison : cong (T.post f) Source.core-mark ∙ marking ≡ Target.marking
  marking-comparison = T.fixed-compose core-mapped core-read
    ∙ cong T.fixed-path (funExt core-gauge)

  image-caps : T.Caps Target.boundary
  image-caps = T.action f marking Source.caps

  circle-composition : image-caps ≡ Target.caps
  circle-composition = T.action-compose Source.P.Draw.core f Source.core-mark marking Source.circle-caps
    ∙ cong (λ p → T.action Target.map p Source.circle-caps) marking-comparison

  complete-image : T.extract {z = I.observation} I.image ≡ Target.caps
  complete-image = T.extract-action f (I.reading .snd) Source.P.panel
    ∙ cong (T.action f marking) Source.complete-caps
    ∙ circle-composition
