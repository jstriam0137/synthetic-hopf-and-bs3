{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SyntheticGeometry.BS3.Selected.ConeImage where

-- A fully marked reading of any contractible cone gives the canonical
-- disk image.  This theorem keeps the actual reading function and the
-- whole interval of meridian calibrations, including both cap paths.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.HLevels
open import Cubical.Data.Sigma
import Cubical.HITs.Susp as S
import SyntheticGeometry.BS3.Selected.CanonicalPanel as C
import SyntheticGeometry.BS3.Selected.ConeReader as Reader
open import SyntheticGeometry.BS3.Selected.BRLongitudeHemisphere using (Interval)

private variable ℓX ℓA : Level

module Image {X : Type ℓX} (x-contr : isContr X) {n s : X}
  (r : Interval → n ≡ s) {A : Type ℓA} (k : A) where
  module Read = Reader.Reader x-contr r
  module Send = C.Send k

  info : Reader.Observation (S.Susp (S.Susp A))
  info = S.north , S.south , (λ i → S.merid (C.chamber k i))

  unit-chart : Read.Charts (S.north , S.south , S.merid {A = Interval})
  unit-chart = Read.chosen _

  produced-disk : Reader.Panels Read.source → C.Disk
  produced-disk d = Read.action unit-chart d

  disk-image : (h : Read.Charts info) (d : Reader.Panels Read.source)
    → Send.normalize (Read.action h d) ≡ Send.send-panel (C.disk-contr .fst)
  disk-image h d = cong Send.normalize (Read.same h (Read.post-chart Send.f unit-chart) d)
    ∙ cong Send.normalize (sym (Read.post-action Send.f unit-chart d))
    ∙ cong Send.send-panel (isContr→isProp C.disk-contr (produced-disk d) (C.disk-contr .fst))
