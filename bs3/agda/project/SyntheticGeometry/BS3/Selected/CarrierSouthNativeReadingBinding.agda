{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=64 #-}
module SyntheticGeometry.BS3.Selected.CarrierSouthNativeReadingBinding where

-- Bind the mapped native normalizer followed by the actual pole-tail
-- gauges to the prescribed plane/read2 target datum. The exact native
-- unit adjustment is retained as a complete frame-and-reader path.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Data.Bool using (true; false; not)
open import Cubical.Data.Sigma
import Cubical.HITs.Join as J
import Cubical.HITs.Susp as S
import SyntheticGeometry.BS3.Selected.SignedCarrierMotion as Signed
import SyntheticGeometry.BS3.Selected.CarrierEquatorReadingData as Equator
import SyntheticGeometry.BS3.Selected.CarrierSouthFrameReadingData as Frame
import SyntheticGeometry.BS3.Selected.CarrierSouthTargetReadingData as Target
import SyntheticGeometry.BS3.Selected.CarrierSouthPlaneDiagram as Plane
import SyntheticGeometry.BS3.Selected.CarrierNativeCaps as Native
import SyntheticGeometry.BS3.Selected.EulerUniformSquare as U
import SyntheticGeometry.BS3.Selected.RelativeSquareMap as Square
import SyntheticGeometry.BS3.Selected.SquareRebaseInterchange as T
import SyntheticGeometry.BS3.Selected.DependentReadingData as Data
import SyntheticGeometry.BS3.Selected.DependentReadingMapComposition as Compose

module Reading (input : Signed.Info not) (A B : Type₀) (e : A ≃ B) (k : B) where
  module Q = Equator.Motion input B k false using (Fill; middle; finish; normalizer; last)
  module F = Frame.Reading input A B e k using (Fill; finish; edges; last)
  module D = Frame.Reading.D input A B e k using (Data; compose; assemble)
  module Map = Frame.Reading.Map input A B e k using (total; map)
  module P = Plane.Reading input A B e using (after; module Reader)
  module Staged = Target.Reading input A B e k using (native)
  module N = Native.Reading input A B e using (edge; south-adjust)
  module L = U.Longitude A B e using (read2; reflected)

  private
    tail : L.reflected (J.inl false) ∙ refl ≡ refl
    tail = sym (rUnit (refl ∙ refl)) ∙ sym (rUnit refl)
    incoming : N.edge true
      ≡ N.edge true ∙ cong S.merid (L.reflected (J.inl false) ∙ refl)
    incoming = rUnit (N.edge true)
      ∙ cong (N.edge true ∙_) (sym (cong (cong S.merid) tail))

  edge-change : P.after ≡ F.edges
  edge-change t j T.top = N.edge true j
  edge-change t j T.bottom = N.edge false j
  edge-change t j T.outgoing = rUnit (N.edge false) t j
  edge-change t j T.incoming = incoming t j

  canonical : D.Data (Map.total Q.finish) F.finish
  canonical = P.after , N.south-adjust
  edge-data : canonical ≡ F.last
  edge-data = D.assemble {s = Map.total Q.finish} {t = F.finish}
    edge-change (rUnit N.south-adjust)

  module Calculation = Compose.Construction Q.Fill F.Fill (T.map L.read2)
    (λ _ → Square.map-square L.read2)
    {x = fst Q.middle} {y = fst Q.finish} {z = fst F.finish}
    Q.normalizer P.after (snd Q.middle) (snd Q.finish) (snd F.finish)
    refl N.south-adjust using (old; sequential; comparison)

  front : Staged.native ≡ Calculation.sequential
  front t .fst = P.Reader.target
  front t .snd = cong (sym Calculation.old ∙_) (lUnit N.south-adjust) t

  comparison : D.compose (Map.map Q.last) F.last ≡ Staged.native
  comparison = sym (front ∙ sym Calculation.comparison
    ∙ cong (D.compose (Map.map Q.last)) edge-data)
