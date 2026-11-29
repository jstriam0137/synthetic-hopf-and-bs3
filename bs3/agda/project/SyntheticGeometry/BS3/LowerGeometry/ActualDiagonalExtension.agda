{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SyntheticGeometry.BS3.LowerGeometry.ActualDiagonalExtension where

-- The actual common-mark to diagonal map admits extension into every
-- two-type.  Its group retraction is derived from the produced binary
-- frame coordinate and the literal finite Dic3 → Common retraction.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Pointed.Base
open import Cubical.Data.Sigma
import Cubical.HITs.PropositionalTruncation as PT
import Cubical.HITs.Truncation as Tr
open import Cubical.Homotopy.Group.Base using (πGr; πFun)
open import Cubical.Algebra.Group.Base
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
import SyntheticGeometry.BS3.Octahedral.BinaryOctahedral as B
import SyntheticGeometry.BS3.Octahedral.Rotations as R
import SyntheticGeometry.BS3.Octahedral.RotationCoordinates as C
import SyntheticGeometry.BS3.Octahedral.Frames as F
import SyntheticGeometry.BS3.Octahedral.DiagonalCharacters as Finite
import SyntheticGeometry.BS3.LowerGeometry.FrameSubgroups as S
import SyntheticGeometry.BS3.LowerGeometry.ActualBinaryCoordinates as Binary
import SyntheticGeometry.BS3.LowerGeometry.MarkedConnectivity as Connected
import SyntheticGeometry.BS3.LowerGeometry.MarkedSpinFrames as Spin
import SyntheticGeometry.BS3.LowerGeometry.RetractionExtension as Ret
import SyntheticGeometry.Cellular.LowerOrbit.DiagonalExtension as D
import SyntheticGeometry.Cellular.SquareTopTests as Square

module Based (t : F.FramesAt C.origin) where
  private
    module Sub = S.Family F.FramesAt t using (w; flag; diagonal; rotation; module Recognized)

  module Chosen (e : GroupIso B.binary-octahedral-group (πGr 0 (F.Frames , Sub.w)))
    (over : (g : B.Form) → Sub.rotation .fst (Iso.fun (e .fst) g) ≡ R.quotient g) where
    private
      module Coordinates = Sub.Recognized e over
        using (flag-iso; diagonal-iso; diagonal-square)
      X Y : Pointed (ℓ-suc ℓ-zero)
      X = F.Marks.Flags , Sub.flag
      Y = F.Marks.DiagonalFrames , (Sub.w , Sub.diagonal)
      v : X →∙ Y
      v = F.Marks.flag-diagonal , refl
      fi = Coordinates.flag-iso .fst
      di = Coordinates.diagonal-iso .fst

    abstract
      back : GroupHom (πGr 0 Y) (πGr 0 X)
      back = compGroupHom (GroupIso→GroupHom Coordinates.diagonal-iso)
        (compGroupHom Finite.diagonal-retract (GroupIso→GroupHom (invGroupIso Coordinates.flag-iso)))
      right : (g : πGr 0 X .fst) → back .fst (πFun 0 v g) ≡ g
      right g = cong (Iso.inv fi)
        (cong (Finite.diagonal-retract .fst)
          (cong (Iso.fun di) (Ret.strict-pi F.Marks.flag-diagonal Sub.flag g)
            ∙ Coordinates.diagonal-square g)
          ∙ Finite.retracts-common (Iso.fun fi g)) ∙ Iso.ret fi g

    abstract
      extension : {ℓ : Level} → D.DiagonalExtension ℓ F.Marks.flag-diagonal
      extension = Ret.Retract.extension X Y v Connected.flag-connected Connected.diagonal-connected
        back right Spin.common-two-type-is-groupoid

abstract
  extension : {ℓ : Level} → D.DiagonalExtension ℓ F.Marks.flag-diagonal
  extension Z level-Z f = Tr.rec (isProp→isSet PT.squash₁)
    (λ t → PT.rec PT.squash₁
      (λ { (e , over) → Based.Chosen.extension t e over Z level-Z f })
      (Binary.Based.frame-coordinate t)) (F.frames-at-connected C.origin .fst)

  diagonal-second : (ℓ : Level) → Square.DiagonalSecond F.Marks.flag-diagonal ℓ
  diagonal-second ℓ = D.into-fourth F.Marks.flag-diagonal extension
