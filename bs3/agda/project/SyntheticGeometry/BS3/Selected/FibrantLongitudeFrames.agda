{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SyntheticGeometry.BS3.Selected.FibrantLongitudeFrames where

-- Auxiliary fibrant identity presentation of the exact longitude frame.
-- Its normalization is compared with the native Path normalization as a
-- complete fixed-cap section, not merely pointwise on square values.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Sigma
import Cubical.Data.Equality.Base as E
import Cubical.Data.Equality.Conversion as EC
import Cubical.HITs.Susp as S
open import SyntheticGeometry.BS3.Selected.Circle
open import SyntheticGeometry.BS3.Selected.BRLongitudeHemisphere
import SyntheticGeometry.BS3.Selected.RelativeSquareMap as R
import SyntheticGeometry.BS3.Selected.FibrantLabelTransport as F
import SyntheticGeometry.BS3.Selected.BRLongitudePanel as P

module Closed (k : Real) where
  module H = ClosedHalf k
  module O = P.Closed k
  module L = F.Labels (S.merid {A = C})
  module Output = R.Sections (λ i → P.MarkedSquare (chamber k i)) S.north S.south
    (R.vertical (S.merid S.north) (S.merid S.south))
    (R.horizontal (S.merid S.north) (S.merid S.south))

  Marking : H.Raw → Type₀
  Marking f = (side : Side) (i : Interval) → f (H.edge-point side i) E.≡ H.edge-value side i
  Edges = Σ H.Raw Marking
  Compatible : Edges → Type₀
  Compatible (f , m) = (m lower-side S.south E.≡ m upper-side S.north)
    × ((m diagonal-side S.north E.≡ m lower-side S.north)
      × (m diagonal-side S.south E.≡ m upper-side S.south))
  Frame = Σ Edges Compatible

  forget : Frame → H.MarkedChart
  forget frame .fst .fst = frame .fst .fst
  forget frame .fst .snd side i = EC.eqToPath (frame .fst .snd side i)
  forget frame .snd .fst = cong EC.eqToPath (EC.eqToPath (frame .snd .fst))
  forget frame .snd .snd .fst = cong EC.eqToPath (EC.eqToPath (frame .snd .snd .fst))
  forget frame .snd .snd .snd = cong EC.eqToPath (EC.eqToPath (frame .snd .snd .snd))

  normalize : (frame : Frame) → P.Layout.Panels (O.layout (forget frame)) → Output.Data
  normalize frame incoming .fst i = L.change
    (frame .fst .snd upper-side S.north) (frame .fst .snd diagonal-side i)
    (frame .fst .snd upper-side i) (frame .fst .snd lower-side i) (incoming .fst i)
  normalize frame incoming .snd .fst = L.mark-vertical (incoming .snd .fst)
    (frame .fst .snd upper-side S.north) (frame .fst .snd diagonal-side S.north)
    (frame .fst .snd lower-side S.north) (frame .snd .snd .fst)
  normalize frame incoming .snd .snd = L.mark-horizontal (incoming .snd .snd)
    (frame .fst .snd upper-side S.north) (frame .fst .snd diagonal-side S.south)
    (frame .fst .snd upper-side S.south) (frame .fst .snd lower-side S.south)
    (frame .snd .snd .snd) (frame .snd .fst)

  normalized-path : (frame : Frame) (incoming : P.Layout.Panels (O.layout (forget frame)))
    → normalize frame incoming ≡ O.normalize (forget frame) incoming
  normalized-path frame incoming = Output.fixed-path _ _
    (λ i → L.change-path
      (frame .fst .snd upper-side S.north) (frame .fst .snd diagonal-side i)
      (frame .fst .snd upper-side i) (frame .fst .snd lower-side i) (incoming .fst i))
    (L.vertical-path (incoming .snd .fst)
      (frame .fst .snd upper-side S.north) (frame .fst .snd diagonal-side S.north)
      (frame .fst .snd lower-side S.north) (frame .snd .snd .fst))
    (L.horizontal-path (incoming .snd .snd)
      (frame .fst .snd upper-side S.north) (frame .fst .snd diagonal-side S.south)
      (frame .fst .snd upper-side S.south) (frame .fst .snd lower-side S.south)
      (frame .snd .snd .snd) (frame .snd .fst))
