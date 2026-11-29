{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SyntheticGeometry.BS3.Selected.CarrierSourceReflectionFaces where

-- Match the chosen core incoming faces to the exact source comparison
-- used by CarrierReflectedGeometry.  All uniqueness below is either in
-- the actual source circle or in the contractible source carrier.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Data.Bool using (Bool; true; false; not)
import Cubical.HITs.Join as J
import Cubical.HITs.Susp as S
open import SyntheticGeometry.BS3.ProjectivePlane using (two-point-origin)
import SyntheticGeometry.BS3.Selected.SignedCarrierMotion as Signed
import SyntheticGeometry.BS3.Selected.CarrierRelativePanel as Circle
import SyntheticGeometry.BS3.Selected.ProjectiveSquare as CircleType
import SyntheticGeometry.BS3.Selected.CarrierReflectedGeometry as Geometry
import SyntheticGeometry.BS3.Selected.CarrierPoleNormalizerData as NorthData
import SyntheticGeometry.BS3.Selected.CarrierSouthNormalizerData as SouthData
import SyntheticGeometry.BS3.Selected.CarrierPoleImage as Native
import SyntheticGeometry.BS3.Selected.PairReflectionCoherence as Pair
import SyntheticGeometry.BS3.Selected.SquareRebaseInterchange as T

module Reading (input : Signed.Info not) (B : Type₀) (k : B) where
  module C = Circle.Source input using (reflected-mark)
  module G = Geometry.Motion input B k using (module At)
  module N = Native.Global input B
    using (leg-mark; reflected-gauge; module P)

  circle : (b : Bool) → C.reflected-mark b
    ≡ Pair.turn (J.push true (not b)) (J.push false (not b))
  circle b = CircleType.groupoid-square two-point-origin _ _ _ _ _ _

  native : (b : Bool) → N.reflected-gauge b
    ≡ cong (λ h → cong (cong N.P.plane) h ∙ N.leg-mark (not b)) (circle b)
      ∙ Pair.natural N.P.plane (J.push true (not b)) (J.push false (not b))
  native b = refl

  module North where
    module D = NorthData.SourceNorth input
      using (core; leg-mark; incoming; module P; module Image)
    module P = D.P using (n; s; paths-contractible; reflected-mark)
    p = J.push true false
    q = J.push false false

    source-reading : P.reflected-mark S.north
      ≡ Pair.turn (cong D.core p) (cong D.core q)
    source-reading = G.At.source S.north
      ∙ sym (rUnit (Pair.turn (cong D.core p) (cong D.core q)))

    incoming : cong (cong D.core) (C.reflected-mark true) ∙ D.leg-mark false
      ≡ D.incoming ∙ P.reflected-mark S.north
    incoming = cong (λ h → cong (cong D.core) h ∙ D.leg-mark false) (circle true)
      ∙ Pair.natural D.core p q
      ∙ cong (D.incoming ∙_) (sym source-reading)

    exact : (λ t j → D.Image.face t j T.incoming) ≡ incoming
    exact = isContr→isProp
      (isContr→isContrPath (isContr→isContrPath P.paths-contractible _ _) _ _) _ _

  module South where
    module D = SouthData.Source input
      using (core; leg-mark; incoming; module P; module Image)
    module P = D.P using (n; s; paths-contractible; reflected-mark)
    p = J.push true true
    q = J.push false true

    source-reading : P.reflected-mark S.south
      ≡ Pair.turn (cong D.core p) (cong D.core q)
    source-reading = G.At.source S.south
      ∙ sym (rUnit (Pair.turn (cong D.core p) (cong D.core q)))

    incoming : cong (cong D.core) (C.reflected-mark false) ∙ D.leg-mark true
      ≡ D.incoming ∙ P.reflected-mark S.south
    incoming = cong (λ h → cong (cong D.core) h ∙ D.leg-mark true) (circle false)
      ∙ Pair.natural D.core p q
      ∙ cong (D.incoming ∙_) (sym source-reading)

    exact : (λ t j → D.Image.face t j T.incoming) ≡ incoming
    exact = isContr→isProp
      (isContr→isContrPath (isContr→isContrPath P.paths-contractible _ _) _ _) _ _
