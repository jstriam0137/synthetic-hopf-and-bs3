{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=64 #-}
module SyntheticGeometry.BS3.Selected.CarrierSouthFrameReadingData where

-- The complete final read2 operation on the exact equatorial normalizer.
-- Its two outgoing gauges, reflected gauge and full cell reader move as
-- one datum; the final native unit tail is left unchanged.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Data.Bool using (true; false; not)
open import Cubical.Data.Sigma
import Cubical.HITs.Join as J
import Cubical.HITs.Susp as S
import SyntheticGeometry.BS3.Selected.SignedCarrierMotion as Signed
import SyntheticGeometry.BS3.Selected.CarrierEquatorReadingData as Equator
import SyntheticGeometry.BS3.Selected.CarrierSouthFrameImage as Frame
import SyntheticGeometry.BS3.Selected.CarrierPanelImage as Image
import SyntheticGeometry.BS3.Selected.EulerUniformSquare as U
import SyntheticGeometry.BS3.Selected.RelativeSquareMap as Square
import SyntheticGeometry.BS3.Selected.SquareRebaseInterchange as T
open import SyntheticGeometry.BS3.Selected.ProfileAssemblyQuad using (edge-path)
import SyntheticGeometry.BS3.Selected.DependentReadingData as Data
import SyntheticGeometry.BS3.Selected.DependentReadingMapComposition as Compose

module Reading (input : Signed.Info not) (A B : Type₀) (e : A ≃ B) (k : B) where
  module Q = Equator.Motion input B k false
    using (Fill; source; finish; target; normalized)
  module F = Frame.Reading input A B e k
    using (out; last; raw; equatorial; module ImageData)
  module M = Image.Reading input A B e k using (module At)
  module At = M.At using (north; south; native)
  module L = U.Longitude A B e using (read2; edge)

  Frame : Type₀
  Frame = T.Frame {X = S.Susp (S.Susp A)} S.north S.south
  Fill : Frame → Type₀
  Fill = T.Fill
  module D = Data.Family Fill
  module Map = Data.Mapping Q.Fill Fill (T.map L.read2)
    (λ _ → Square.map-square L.read2)

  source : D.Total
  source = Map.total Q.source
  target-fixed : Frame
  target-fixed = T.quad (S.merid S.north) (S.merid S.south)
    (S.merid S.south) (S.merid S.north)
  finish : D.Total
  finish = target-fixed , At.native S.south
  edges : T.map L.read2 (fst Q.finish) ≡ target-fixed
  edges t T.top = L.edge (J.inl true) t
  edges t T.bottom = L.edge (J.inl false) t
  edges t T.outgoing = F.out t
  edges t T.incoming = F.last t
  last : D.Data (Map.total Q.finish) finish
  last = edges , refl

  target : fst source ≡ target-fixed
  target = edge-path
    (At.north S.south) (At.south S.south)
    (F.ImageData.outgoing F.equatorial) (F.ImageData.incoming F.equatorial)
  actual : D.Data source finish
  actual = target , F.ImageData.cell F.equatorial
  mapped : D.Data source finish
  mapped = D.compose (Map.map Q.normalized) last

  module Calculation = Compose.Construction Q.Fill Fill (T.map L.read2)
    (λ _ → Square.map-square L.read2)
    {x = fst Q.source} {y = fst Q.finish} {z = target-fixed}
    Q.target edges (snd Q.source) (snd Q.finish) (snd finish)
    (snd Q.normalized) refl using (γ; old; along; sequential; comparison)

  front : actual ≡ Calculation.sequential
  front t .fst j T.top = At.north S.south j
  front t .fst j T.bottom = At.south S.south j
  front t .fst j T.outgoing = F.ImageData.outgoing F.equatorial j
  front t .fst j T.incoming = F.ImageData.incoming F.equatorial j
  front t .snd = cong (sym Calculation.old ∙_) (rUnit Calculation.along) t

  comparison : actual ≡ mapped
  comparison = front ∙ sym Calculation.comparison
