{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SyntheticGeometry.BS3.Selected.CarrierNorthSourceFaces where

-- Exact alternative presentations of the chosen source/core faces.
-- All higher uniqueness here is confined to the original contractible
-- source carrier, before any image in the target sphere is taken.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Data.Sigma
open import Cubical.Data.Bool using (true; false; not)
import Cubical.HITs.Join as J
import SyntheticGeometry.BS3.Selected.SignedCarrierMotion as Signed
import SyntheticGeometry.BS3.Selected.CarrierPoleNormalizerData as Normalizer
import SyntheticGeometry.BS3.Selected.MarkedInverseCoherence as Marked
import SyntheticGeometry.BS3.Selected.SquareRebaseInterchange as T

module Source (input : Signed.Info not) where
  module D = Normalizer.SourceNorth input
    using (core; leg-mark; module P; module C; module Image)
  module P = D.P using (n; s; paths-contractible; north-mark; south-mark)
  module C = D.C using (north-mark; south-mark)
  module Image = D.Image using (face)
  core = D.core

  face-prop : {p q : P.n ≡ P.s} {r s : p ≡ q} → isProp (r ≡ s)
  face-prop {p} {q} {r} {s} = isContr→isProp
    (isContr→isContrPath (isContr→isContrPath P.paths-contractible p q) r s)

  north-p : J.inl false ≡ J.inr true
  north-p = J.push false true
  north-q : J.inr true ≡ J.inl true
  north-q = sym (J.push true true)
  north-pole = cong (cong core) (input .snd true) ∙ congFunct core north-p north-q
  north-mark = cong sym north-pole ∙ symDistr (cong core north-p) (cong core north-q)
  source-north : P.north-mark ≡ north-mark
  source-north = isContr→isProp
    (isContr→isContrPath P.paths-contractible _ _) _ _

  north : cong (cong core) C.north-mark ∙ D.leg-mark true ≡ refl ∙ P.north-mark
  north = Marked.inverse core north-p north-q (input .snd true)
    ∙ sym source-north ∙ lUnit P.north-mark
  north-exact : (λ t j → Image.face t j T.top) ≡ north
  north-exact = face-prop _ _

  south-p : J.inl true ≡ J.inr false
  south-p = J.push true false
  south-q : J.inr false ≡ J.inl false
  south-q = sym (J.push false false)
  south-mark = cong (cong core) (input .snd false) ∙ congFunct core south-p south-q
  source-south : P.south-mark ≡ south-mark
  source-south = isContr→isProp
    (isContr→isContrPath P.paths-contractible _ _) _ _

  south : cong (cong core) C.south-mark ∙ D.leg-mark false ≡ refl ∙ P.south-mark
  south = sym source-south ∙ lUnit P.south-mark
  south-exact : (λ t j → Image.face t j T.bottom) ≡ south
  south-exact = face-prop _ _

  outgoing : refl ∙ D.leg-mark true ≡ D.leg-mark true ∙ refl
  outgoing = sym (lUnit (D.leg-mark true)) ∙ rUnit (D.leg-mark true)
  outgoing-exact : (λ t j → Image.face t j T.outgoing) ≡ outgoing
  outgoing-exact = face-prop _ _
