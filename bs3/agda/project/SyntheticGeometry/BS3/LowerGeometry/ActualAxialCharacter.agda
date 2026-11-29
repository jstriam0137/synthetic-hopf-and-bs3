{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SyntheticGeometry.BS3.LowerGeometry.ActualAxialCharacter where

-- The original axial polar map is identified with the literal finite
-- sign character.  The quarter turn lifts through its own signed cover,
-- whose loops the produced polar map kills; surjectivity fixes the other
-- generator.  No independently chosen geometric probe is used.
open import Cubical.Foundations.Prelude hiding (Lift)
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Sigma
import Cubical.HITs.PropositionalTruncation as PT
open import Cubical.Homotopy.Group.Base using (πGr)
open import Cubical.Algebra.Group.Base
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import SyntheticGeometry.BS3.TorsorFundamentalGroup using (group-action-on-paths)
open import SyntheticGeometry.BS3.ProjectivePlane using (Plane)
import SyntheticGeometry.BS3.Octahedral.BinaryOctahedral as B
import SyntheticGeometry.BS3.Octahedral.Rotations as R
import SyntheticGeometry.BS3.Octahedral.RotationCoordinates as C
import SyntheticGeometry.BS3.Octahedral.Frames as F
import SyntheticGeometry.BS3.Octahedral.AxialCharacters as Axial
import SyntheticGeometry.BS3.Octahedral.SignCharacters as Sign
import SyntheticGeometry.BS3.Octahedral.TriangleRotationLifts as Triangle
import SyntheticGeometry.BS3.Octahedral.TwoElementCharacter as Two
import SyntheticGeometry.BS3.LowerGeometry.FrameSubgroups as Subgroups
import SyntheticGeometry.BS3.LowerGeometry.PositiveQuarterLift as Positive
import SyntheticGeometry.BS3.LowerGeometry.AxialSignMap as Map
import SyntheticGeometry.BS3.LowerGeometry.PlaneCoordinates as PlaneCoordinates

module Based (t : F.FramesAt C.origin) where
  private
    module Sub = Subgroups.Family F.FramesAt t using (w; axis; rotation; module Ax; module Recognized)
    a : F.Marks.Axial
    a = Sub.w , Sub.axis
    K = πGr 0 (F.Marks.Axial , a)
    T = πGr 0 (Plane , Map.plane-map a)
    h = group-action-on-paths Map.plane-map a
    module Lift = Positive.Based t using (sign; quarter-lifts)

  module Chosen (e : GroupIso B.binary-octahedral-group (πGr 0 (F.Frames , Sub.w)))
    (over : (g : B.Form) → Sub.rotation .fst (Iso.fun (e .fst) g) ≡ R.quotient g) where
    private
      module Coordinates = Sub.Recognized e over using (axis-iso; axis-projects)
      us = Coordinates.axis-iso
      generator = Iso.inv (us .fst) Axial.a16
      turn : Sub.rotation .fst (Sub.Ax.inclusion .fst generator) ≡ Triangle.quarter
      turn = cong (Sub.rotation .fst)
        (sym (Iso.sec (e .fst) (Sub.Ax.inclusion .fst generator))
          ∙ cong (Iso.fun (e .fst)) (sym (Coordinates.axis-projects generator)))
        ∙ over (Iso.fun (us .fst) generator .fst)
        ∙ cong R.quotient (cong fst (Iso.sec (us .fst) Axial.a16))
      lifted = Lift.quarter-lifts generator turn
      kill-quarter : h .fst generator ≡ GroupStr.1g (T .snd)
      kill-quarter = sym (cong (h .fst) (lifted .snd))
        ∙ Map.kernel (a , Lift.sign) (lifted .fst)

    axial : (ls : GroupIso T Sign.sign-group) (g : K .fst)
      → Iso.fun (ls .fst) (h .fst g) ≡ Sign.axial-character .fst (Iso.fun (us .fst) g)
    axial ls g = sym (cong (λ g → Iso.fun (ls .fst) (h .fst g)) (Iso.ret (us .fst) g))
      ∙ Two.axis-character phi onto kill (Iso.fun (us .fst) g)
      where
      phi = compGroupHom (GroupIso→GroupHom (invGroupIso us))
        (compGroupHom h (GroupIso→GroupHom ls))
      onto : (b : Sign.sign-group .fst) → PT.∥ fiber (phi .fst) b ∥₁
      onto b = PT.map (λ { (x , p) → Iso.fun (us .fst) x ,
        cong (Iso.fun (ls .fst)) (cong (h .fst) (Iso.ret (us .fst) x) ∙ p)
          ∙ Iso.sec (ls .fst) b }) (Map.onto a (Iso.inv (ls .fst) b))
      kill : phi .fst Axial.a16 ≡ GroupStr.1g (Sign.sign-group .snd)
      kill = cong (Iso.fun (ls .fst)) kill-quarter ∙ IsGroupHom.pres1 (ls .snd)

    with-plane-chart : PT.∥ Σ[ ls ∈ GroupIso T Sign.sign-group ]
      ((g : K .fst) → Iso.fun (ls .fst) (h .fst g)
        ≡ Sign.axial-character .fst (Iso.fun (us .fst) g)) ∥₁
    with-plane-chart = PT.map (λ ls → ls , axial ls) (PlaneCoordinates.plane-coordinates (Map.plane-map a))
