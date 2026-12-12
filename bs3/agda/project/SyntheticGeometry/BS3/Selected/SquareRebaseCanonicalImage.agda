{-# OPTIONS --safe --cubical --guardedness #-}
module SyntheticGeometry.BS3.Selected.SquareRebaseCanonicalImage where

-- The complete image with its composed target marking is exactly the
-- original map-change/compose-change path. The identity raw reader and
-- its literal unit fillers are discharged by the checked unit cube.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.GroupoidLaws
import SyntheticGeometry.BS3.Selected.RelativeSquareMap as R
import SyntheticGeometry.BS3.Selected.SquareRebaseInterchange as I
import SyntheticGeometry.BS3.Selected.SquareRebaseInterchangeImage as Image
import SyntheticGeometry.BS3.Selected.SquareRebaseIdentityImage as Identity

private variable ℓX ℓY : Level

module At {X : Type ℓX} {Y : Type ℓY} (f : X → Y) {n s : X}
  {x x′ : I.Frame n s} {y′ : I.Frame (f n) (f s)}
  (u : x ≡ x′) (j : I.map f x′ ≡ y′) (cell : I.Fill x) where

  target : I.map f x ≡ y′
  target = cong (I.map f) u ∙ j
  raw : I.Fill (I.map f x)
  raw = R.map-square f cell
  before : I.map f x ≡ I.map f x
  before = refl
  face : target ≡ before ∙ target
  face = refl ∙ lUnit target
  reading : I.read f before cell ≡ raw
  reading = transportRefl raw
  image : I.read f j (I.change u cell) ≡ I.change target raw
  image = Image.image f u target before j face cell raw reading
  sequential : I.read f j (I.change u cell) ≡ I.change target raw
  sequential = cong (I.change j) (I.map-change f u cell)
    ∙ I.compose-change (cong (I.map f) u) j raw
  exact : image ≡ sequential
  exact = Identity.simplify f u target j refl cell
    ∙ cong (cong (I.change j) (I.map-change f u cell) ∙_)
      (sym (rUnit (I.compose-change (cong (I.map f) u) j raw)))
