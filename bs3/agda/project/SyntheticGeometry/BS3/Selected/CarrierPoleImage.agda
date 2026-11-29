{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SyntheticGeometry.BS3.Selected.CarrierPoleImage where

-- The directly normalized equatorial columns are literal circle images
-- with all four pair gauges retained.  Their two caps therefore have a
-- common source before a hemisphere parameter is introduced.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.Path
open import Cubical.Data.Sigma
open import Cubical.Data.Bool using (Bool; true; false; not)
import Cubical.HITs.Join as J
open import SyntheticGeometry.BS3.ProjectivePlane using (two-point-origin)
import SyntheticGeometry.BS3.Selected.SignedCarrierMotion as Signed
import SyntheticGeometry.BS3.Selected.CarrierRelativePanel as Circle
import SyntheticGeometry.BS3.Selected.ProjectiveSquare as CircleType
import SyntheticGeometry.BS3.Selected.ProjectiveSweep as Sweep
import SyntheticGeometry.BS3.Selected.CarrierColumns as Columns
import SyntheticGeometry.BS3.Selected.CarrierLongitude as Longitude
import SyntheticGeometry.BS3.Selected.ColumnNormalization as Normalization
import SyntheticGeometry.BS3.Selected.RelativeSquareMap as R
import SyntheticGeometry.BS3.Selected.SquareEdges as E
import SyntheticGeometry.BS3.Selected.SquareRebaseNaturality as Rebase
import SyntheticGeometry.BS3.Selected.OuterColumns as O
import SyntheticGeometry.BS3.Selected.EulerUniformSquare as U
import SyntheticGeometry.BS3.Selected.MapSymmetryCoherence as Symmetry
import SyntheticGeometry.BS3.Selected.PairReflectionCoherence as Pair

private
  variable ℓX ℓY : Level

  marked-inverse : {X : Type ℓX} {Y : Type ℓY} (f : X → Y)
    {x y z : X} (p : x ≡ y) (q : y ≡ z) {h : x ≡ z} (u : h ≡ p ∙ q)
    → cong (cong f) (cong sym u ∙ symDistr p q) ∙ congFunct f (sym q) (sym p)
      ≡ cong sym (cong (cong f) u ∙ congFunct f p q)
          ∙ symDistr (cong f p) (cong f q)
  marked-inverse f p q u =
    cong (_∙ cn) (congFunct (cong f) (cong sym u) (symDistr p q))
    ∙ sym (assoc a s cn)
    ∙ cong (a ∙_) (Symmetry.natural f p q)
    ∙ assoc a cp d
    ∙ cong (_∙ d) (sym (congFunct sym (cong (cong f) u) (congFunct f p q)))
    where
    a = cong sym (cong (cong f) u)
    s = cong (cong f) (symDistr p q)
    cn = congFunct f (sym q) (sym p)
    cp = cong sym (congFunct f p q)
    d = symDistr (cong f p) (cong f q)

  inverse-natural : {X : Type ℓX} {Y : Type ℓY} (f : X → Y)
    {x y z : X} (p : x ≡ y) (q : y ≡ z)
    → cong (cong f) (cong sym (sym (symDistr p q))) ∙ congFunct f p q
      ≡ cong sym (congFunct f (sym q) (sym p))
        ∙ cong sym (sym (symDistr (cong f p) (cong f q)))
  inverse-natural f p q = Pair.natural f p (sym q)

module Global (input : Signed.Info not) (B : Type₀) where
  module C = Circle.Source input
  module D = Columns.Draw Bool not (input .fst)
  module P = Sweep.Motion Bool not (input .fst) B
  module N = Normalization.Construction input B

  leg-mark : (b : Bool) → cong P.plane (C.leg b) ≡ U.arc (J.inl b)
  leg-mark b = O.pair-map P.plane (J.push true b) (J.push false b)

  north-gauge : cong (cong P.plane) C.north-mark ∙ leg-mark true ≡ refl ∙ N.north
  north-gauge = marked-inverse P.plane (J.push false true) (sym (J.push true true))
      (input .snd true) ∙ lUnit N.north

  south-gauge : cong (cong P.plane) C.south-mark ∙ leg-mark false ≡ refl ∙ N.south
  south-gauge = lUnit N.south

  outgoing-gauge : (b : Bool) → refl ∙ leg-mark b ≡ leg-mark b ∙ refl
  outgoing-gauge b = sym (lUnit (leg-mark b)) ∙ rUnit (leg-mark b)

  incoming-mark : (b : Bool)
    → cong P.plane (sym (J.push false (not b) ∙ sym (J.push true (not b))))
      ≡ sym (J.push false (J.inl (not b)) ∙ sym (J.push true (J.inl (not b))))
  incoming-mark b = cong sym (congFunct P.plane (J.push false (not b))
    (sym (J.push true (not b))))

  reflected-gauge : (b : Bool)
    → cong (cong P.plane) (C.reflected-mark b) ∙ leg-mark (not b)
      ≡ incoming-mark b ∙ N.reflected (J.inl b)
  reflected-gauge b = cong (λ h → cong (cong P.plane) h ∙ leg-mark (not b)) source-inverse
    ∙ inverse-natural P.plane (J.push true (not b)) (sym (J.push false (not b)))
    where
    source-inverse : C.reflected-mark b
      ≡ cong sym (sym (symDistr (J.push true (not b)) (sym (J.push false (not b)))))
    source-inverse = CircleType.groupoid-square two-point-origin _ _ _ _ _ _

  image : (b : Bool)
    → E.mapped P.plane (leg-mark true) (leg-mark false)
        (leg-mark b) (leg-mark (not b)) (C.circle-native b)
      ≡ N.direct (J.inl b) (P.shared b)
  image b = Rebase.image P.plane C.north-mark C.south-mark refl (C.reflected-mark b)
    (leg-mark true) (leg-mark false) (leg-mark b) (leg-mark (not b))
    refl refl (leg-mark b) (incoming-mark b)
    N.north N.south refl (N.reflected (J.inl b))
    north-gauge south-gauge (outgoing-gauge b) (reflected-gauge b)
    (Longitude.read (D.circle-column b) true false)
    (Longitude.read (P.shared b) true false)
    (fromPathP (Longitude.read-map P.plane (D.circle-column b) true false))

  north-cap : N.direct (J.inl true) (P.shared true)
    ≡ R.vertical (U.arc (J.inl true)) (U.arc (J.inl false))
  north-cap = sym (image true)
    ∙ cong (E.change (leg-mark true) (leg-mark false) (leg-mark true) (leg-mark false))
      (cong (R.map-square P.plane) C.north-cap
        ∙ R.Mapping.vertical-cap P.plane (C.leg true) (C.leg false))
    ∙ R.Labels.change-vertical (λ p → p) (leg-mark true) (leg-mark false)

  south-cap : N.direct (J.inl false) (P.shared false)
    ≡ R.horizontal (U.arc (J.inl true)) (U.arc (J.inl false))
  south-cap = sym (image false)
    ∙ cong (E.change (leg-mark true) (leg-mark false) (leg-mark false) (leg-mark true))
      (cong (R.map-square P.plane) C.south-cap
        ∙ R.Mapping.horizontal-cap P.plane (C.leg true) (C.leg false))
    ∙ R.Labels.change-horizontal (λ p → p) (leg-mark true) (leg-mark false)
