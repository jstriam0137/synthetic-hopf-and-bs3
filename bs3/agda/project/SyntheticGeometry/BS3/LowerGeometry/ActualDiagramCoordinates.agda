{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SyntheticGeometry.BS3.LowerGeometry.ActualDiagramCoordinates where

-- All five group coordinates and all six comparison squares are
-- produced for the actual marked-frame span.  The axial map is the
-- retained physical polar chart; the diagonal character is forced by
-- its flagwise agreement and the complete pushout matching path.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Data.Sigma
import Cubical.HITs.PropositionalTruncation as PT
import Cubical.HITs.Pushout.Base as P
open import Cubical.Homotopy.Group.Base using (πGr; πFun; πHom)
open import Cubical.Algebra.Group.Base
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import SyntheticGeometry.BS3.ProjectivePlane using (Plane)
open import SyntheticGeometry.Cellular.LowerOrbit.CharacterPushout using (pi-comp)
import SyntheticGeometry.Cellular.LowerOrbit.CharacterPushout as Pushout
import SyntheticGeometry.BS3.Octahedral.BinaryOctahedral as B
import SyntheticGeometry.BS3.Octahedral.Rotations as R
import SyntheticGeometry.BS3.Octahedral.RotationCoordinates as C
import SyntheticGeometry.BS3.Octahedral.Frames as F
import SyntheticGeometry.BS3.Octahedral.Subgroups as Finite
import SyntheticGeometry.BS3.Octahedral.SignCharacters as Sign
import SyntheticGeometry.BS3.Octahedral.UniqueDiagonalCharacter as Unique
import SyntheticGeometry.BS3.Octahedral.LowerGroupCoordinates as Groups
import SyntheticGeometry.BS3.LowerGeometry.FrameSubgroups as Subgroups
import SyntheticGeometry.BS3.LowerGeometry.ActualBinaryCoordinates as Binary
import SyntheticGeometry.BS3.LowerGeometry.ActualAxialCharacter as Axial
import SyntheticGeometry.BS3.LowerGeometry.AxialSignMap as Axis
import SyntheticGeometry.BS3.LowerGeometry.PlaneCoordinates as Plane
import SyntheticGeometry.BS3.LowerGeometry.RetractionExtension as Ret

module Maps (diagonal : F.Marks.DiagonalFrames → Plane)
  (agreement : (j : F.Marks.Flags)
    → Axis.plane-map (F.Marks.flag-axis j) ≡ diagonal (F.Marks.flag-diagonal j)) where

  plane-map : F.Marks.OrbitOverlap → Plane
  plane-map (P.inl a) = Axis.plane-map a
  plane-map (P.inr d) = diagonal d
  plane-map (P.push j i) = agreement j i

  module Based (t : F.FramesAt C.origin) where
    private
      module Sub = Subgroups.Family F.FramesAt t using
        (w; axis; diagonal; flag; rotation; module Recognized)
    module Diagram = Pushout.Diagram F.Marks.flag-axis F.Marks.flag-diagonal
      Sub.flag plane-map F.Marks.forget-marks
      using (J∙; U∙; V∙; E∙; L∙; T∙; ju; jv; iu; iv; lp; rp; square)
    Coordinates : Type₁
    Coordinates = Groups.Geometry.Coordinates F.Marks.flag-axis F.Marks.flag-diagonal
      Sub.flag plane-map F.Marks.forget-marks
    private
      module D = Diagram
      a : F.Marks.Axial
      a = Sub.w , Sub.axis
      d : F.Marks.DiagonalFrames
      d = Sub.w , Sub.diagonal

      left-composite : Path (D.U∙ →∙ D.L∙) (D.lp ∘∙ D.iu) (Axis.plane-map , refl)
      left-composite i = Axis.plane-map , sym (lUnit refl) i
      right-axis-composite : Path (D.U∙ →∙ D.T∙) (D.rp ∘∙ D.iu) (fst , refl)
      right-axis-composite i = fst , sym (lUnit refl) i
      right-diagonal-composite : Path (D.V∙ →∙ D.T∙) (D.rp ∘∙ D.iv) (fst , refl)
      right-diagonal-composite i = fst , sym (lUnit refl) i

    module Chosen
      (e : GroupIso B.binary-octahedral-group (πGr 0 D.T∙))
      (over : (g : B.Form) → Sub.rotation .fst (Iso.fun (e .fst) g) ≡ R.quotient g)
      (ls : GroupIso (πGr 0 D.L∙) Sign.sign-group) where
      private
        module S = Sub.Recognized e over using
          (axis-iso; diagonal-iso; flag-iso; axis-projects; diagonal-projects; axis-square; diagonal-square)
        module Character = Axial.Based.Chosen t e over using (axial)
        us : GroupIso (πGr 0 D.U∙) Finite.Q16
        us = S.axis-iso
        vs : GroupIso (πGr 0 D.V∙) Finite.Dic3
        vs = S.diagonal-iso
        js : GroupIso (πGr 0 D.J∙) Finite.Common
        js = S.flag-iso
        ts : GroupIso (πGr 0 D.T∙) B.binary-octahedral-group
        ts = invGroupIso e
        lu : GroupHom (πGr 0 D.U∙) (πGr 0 D.L∙)
        lu = compGroupHom {G = πGr 0 D.E∙} (πHom 0 D.iu) (πHom 0 D.lp)
        lv : GroupHom (πGr 0 D.V∙) (πGr 0 D.L∙)
        lv = compGroupHom {G = πGr 0 D.E∙} (πHom 0 D.iv) (πHom 0 D.lp)

        ju-square : (g : πGr 0 D.J∙ .fst)
          → Iso.fun (us .fst) (πFun 0 D.ju g) ≡ Finite.common-q16 .fst (Iso.fun (js .fst) g)
        ju-square g = cong (Iso.fun (us .fst)) (Ret.strict-pi F.Marks.flag-axis Sub.flag g)
          ∙ S.axis-square g
        jv-square : (g : πGr 0 D.J∙ .fst)
          → Iso.fun (vs .fst) (πFun 0 D.jv g) ≡ Finite.common-dic3 .fst (Iso.fun (js .fst) g)
        jv-square g = cong (Iso.fun (vs .fst)) (Ret.strict-pi F.Marks.flag-diagonal Sub.flag g)
          ∙ S.diagonal-square g
        lu-square : (g : πGr 0 D.U∙ .fst)
          → Iso.fun (ls .fst) (lu .fst g) ≡ Sign.axial-character .fst (Iso.fun (us .fst) g)
        lu-square g = cong (Iso.fun (ls .fst))
          (sym (pi-comp D.iu D.lp g)
            ∙ cong {A = D.U∙ →∙ D.L∙} (λ f → πFun 0 f g) left-composite
            ∙ Ret.strict-pi Axis.plane-map a g)
          ∙ Character.axial ls g
        meet : (g : πGr 0 D.J∙ .fst) → lu .fst (πFun 0 D.ju g) ≡ lv .fst (πFun 0 D.jv g)
        meet g = cong (πFun 0 D.lp)
          (sym (pi-comp D.ju D.iu g) ∙ cong {A = D.J∙ →∙ D.E∙} (λ f → πFun 0 f g) D.square
            ∙ pi-comp D.jv D.iv g)
        module Diagonal = Unique.Square
          (πGr 0 D.J∙) (πGr 0 D.U∙) (πGr 0 D.V∙) (πGr 0 D.L∙)
          (πHom 0 D.ju) (πHom 0 D.jv) lu lv js us vs ls
          ju-square jv-square lu-square meet using (diagonal)
        ru-square : (g : πGr 0 D.U∙ .fst)
          → Iso.fun (ts .fst) (πFun 0 D.rp (πFun 0 D.iu g))
            ≡ Finite.q16-inclusion .fst (Iso.fun (us .fst) g)
        ru-square g = cong (Iso.inv (e .fst))
          (sym (pi-comp D.iu D.rp g)
            ∙ cong {A = D.U∙ →∙ D.T∙} (λ f → πFun 0 f g) right-axis-composite
            ∙ Ret.strict-pi fst a g)
          ∙ sym (S.axis-projects g)
        rv-square : (g : πGr 0 D.V∙ .fst)
          → Iso.fun (ts .fst) (πFun 0 D.rp (πFun 0 D.iv g))
            ≡ Finite.dic3-inclusion .fst (Iso.fun (vs .fst) g)
        rv-square g = cong (Iso.inv (e .fst))
          (sym (pi-comp D.iv D.rp g)
            ∙ cong {A = D.V∙ →∙ D.T∙} (λ f → πFun 0 f g) right-diagonal-composite
            ∙ Ret.strict-pi fst d g)
          ∙ sym (S.diagonal-projects g)

      abstract
        coordinates : Coordinates
        coordinates = record
          { j-iso = js ; u-iso = us ; v-iso = vs ; l-iso = ls ; t-iso = ts
          ; ju-square = ju-square ; jv-square = jv-square
          ; lu-square = lu-square ; lv-square = Diagonal.diagonal
          ; ru-square = ru-square ; rv-square = rv-square }

    abstract
      coordinates : PT.∥ Coordinates ∥₁
      coordinates = PT.rec PT.squash₁
        (λ { (e , over) → PT.map (Chosen.coordinates e over)
          (Plane.plane-coordinates (Axis.plane-map a)) }) (Binary.Based.frame-coordinate t)
