{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SyntheticGeometry.BS3.Selected.NormalizePoleCaps where

-- The two endpoint operations of Canonical.Send.normalize are one
-- common operation on complete square/cap data.  The fixed native caps
-- retain that operation and are returned to the exact direct squares
-- along their explicit transportRefl paths.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Data.Sigma
import Cubical.HITs.Susp as S
open import SyntheticGeometry.BS3.Selected.Circle using (Real)
import SyntheticGeometry.BS3.Selected.SignedCarrierMotion as Signed
import SyntheticGeometry.BS3.Selected.CarrierCommonCaps as Common
import SyntheticGeometry.BS3.Selected.CarrierNativeCaps as Native
import SyntheticGeometry.BS3.Selected.CarrierInducedReading as Induced
import SyntheticGeometry.BS3.Selected.CarrierDirectLongitude as Direct
import SyntheticGeometry.BS3.Selected.CanonicalPanel as Canonical
import SyntheticGeometry.BS3.Selected.ConeReader as Reader
import SyntheticGeometry.BS3.Selected.RelativeSquareMap as R
import SyntheticGeometry.BS3.Selected.RelativeCapReadback as Readback
import SyntheticGeometry.BS3.Selected.TwoPoleCaps as T
import SyntheticGeometry.BS3.Selected.TwoPoleCapSquares as Squares

private variable ℓ : Level

boundary : (A : Type ℓ) → T.Boundary (S.Susp (S.Susp A))
boundary A = S.north , S.south , S.merid S.north , S.merid S.south
Data : (A : Type ℓ) → Type ℓ
Data A = T.Caps (boundary A)

normalize : {A : Type ℓ} → Data A → Data A
normalize c .fst .fst = R.Labels.change S.merid refl refl refl refl (c .fst .fst)
normalize c .fst .snd = R.Labels.mark-vertical S.merid (c .fst .snd) refl refl refl refl
normalize c .snd .fst = R.Labels.change S.merid refl refl refl refl (c .snd .fst)
normalize c .snd .snd = R.Labels.mark-horizontal S.merid (c .snd .snd)
  refl refl refl refl refl refl

observation : {A : Type ℓ} → A → Reader.Observation (S.Susp (S.Susp A))
observation k = S.north , S.south , (λ i → S.merid (Canonical.chamber k i))

collect : {A : Type ℓ} (k : A)
  → Canonical.Glue.OnArc (Canonical.SquareAt {A = A}) Canonical.north Canonical.south k
    → Data A
collect k u = (u .fst S.north , u .snd .fst) , (u .fst S.south , u .snd .snd)

collect-normalize : {A : Type ℓ} (k : A) (u : Reader.Panels (observation k))
  → collect k (Canonical.Send.normalize k u)
    ≡ normalize (T.extract {z = observation k} u)
collect-normalize k u = refl

module Selected where
  module N = Native.Selected
  north-return : normalize N.caps .fst .fst ≡ Direct.direct S.north
  north-return = transportRefl (Direct.direct S.north)
  south-return : normalize N.caps .snd .fst ≡ Direct.direct S.south
  south-return = transportRefl (Direct.direct S.south)

  caps : Data Real
  caps = Squares.replace (normalize N.caps) north-return south-return
  from-common : normalize N.N.C.caps ≡ caps
  from-common = cong normalize N.from-common
    ∙ Squares.replacement (normalize N.caps) north-return south-return

  north-cap : Direct.direct S.north ≡ Canonical.north
  north-cap = caps .fst .snd
  south-cap : Direct.direct S.south ≡ Canonical.south
  south-cap = caps .snd .snd

module Reading (k : Real) where
  module C = Common.Reading Signed.literal-input Real Real (idEquiv Real) k
  module I = Induced.Reading Signed.literal-input Real Real (idEquiv Real) k
  source = Canonical.Send.normalize k I.image

  complete-image : collect k source ≡ Selected.caps
  complete-image = collect-normalize k I.image
    ∙ cong normalize C.complete-image
    ∙ Selected.from-common

  image-north : source .fst S.north ≡ Direct.direct S.north
  image-north = cong (λ c → c .fst .fst) complete-image
  image-south : source .fst S.south ≡ Direct.direct S.south
  image-south = cong (λ c → c .snd .fst) complete-image

  cap-north : sym image-north ∙ source .snd .fst ≡ Selected.north-cap
  cap-north = Readback.path-cap (source .fst S.north , source .snd .fst)
    (Direct.direct S.north , Selected.north-cap) (cong fst complete-image)
  cap-south : sym image-south ∙ source .snd .snd ≡ Selected.south-cap
  cap-south = Readback.path-cap (source .fst S.south , source .snd .snd)
    (Direct.direct S.south , Selected.south-cap) (cong snd complete-image)
