{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SyntheticGeometry.BS3.Selected.CarrierPoleNormalizerData where

-- Bind the actual source and native pole normalizers to the checked
-- complete image calculus.  All raw readings and all four face proofs
-- are the already-prescribed comparison terms.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Data.Bool using (Bool; true; false; not)
import Cubical.HITs.Join as J
import Cubical.HITs.Susp as S
import SyntheticGeometry.BS3.Selected.SignedCarrierMotion as Signed
import SyntheticGeometry.BS3.Selected.CarrierNorthSourceData as North
import SyntheticGeometry.BS3.Selected.CarrierPoleImage as Pole
import SyntheticGeometry.BS3.Selected.CarrierLongitude as Longitude
import SyntheticGeometry.BS3.Selected.OuterColumns as O
import SyntheticGeometry.BS3.Selected.SquareRebaseInterchangeImage as Rebase

module SourceNorth (input : Signed.Info not) where
  module Src = North.Source input
  module P = Src.P
  module C = Src.C
  core = Src.core
  leg-mark = Src.leg-mark

  edge-prop : {p q : P.n ≡ P.s} → isProp (p ≡ q)
  edge-prop {p} {q} = isContr→isProp
    (isContr→isContrPath P.paths-contractible p q)
  incoming : cong core (sym (O.pair (J.push false false) (J.push true false)))
    ≡ sym (P.incoming S.north)
  incoming = cong sym (O.pair-map core (J.push false false) (J.push true false))

  module Image = Rebase.Quad core C.north-mark C.south-mark refl (C.reflected-mark true)
    (leg-mark true) (leg-mark false) (leg-mark true) (leg-mark false)
    refl refl (leg-mark true) incoming
    P.north-mark P.south-mark refl (P.reflected-mark S.north)
    (edge-prop _ _) (edge-prop _ _) (edge-prop _ _) (edge-prop _ _)
    (Longitude.read (Src.D.circle-column true) true false) (P.raw S.north)
    (fromPathP (Longitude.read-map core (Src.D.circle-column true) true false))

  exact : Image.calculation ≡ Src.circle-image
  exact = Image.exact

module Native (input : Signed.Info not) (B : Type₀) (b : Bool) where
  module P = Pole.Global input B
  module C = P.C

  module Image = Rebase.Quad P.P.plane C.north-mark C.south-mark refl (C.reflected-mark b)
    (P.leg-mark true) (P.leg-mark false) (P.leg-mark b) (P.leg-mark (not b))
    refl refl (P.leg-mark b) (P.incoming-mark b)
    P.N.north P.N.south refl (P.N.reflected (J.inl b))
    P.north-gauge P.south-gauge (P.outgoing-gauge b) (P.reflected-gauge b)
    (Longitude.read (P.D.circle-column b) true false)
    (Longitude.read (P.P.shared b) true false)
    (fromPathP (Longitude.read-map P.P.plane (P.D.circle-column b) true false))

  exact : Image.calculation ≡ P.image b
  exact = Image.exact
