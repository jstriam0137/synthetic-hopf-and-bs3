{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SyntheticGeometry.BS3.Selected.CarrierNativeCapProjection where

-- The literal square projections of the complete common-to-native cap
-- data.  Naturality of the exact square-action readback exposes the
-- common circle image, both map actions, and the native unit gauges.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.Path
open import Cubical.Data.Sigma
open import Cubical.Data.Bool using (Bool; true; false; not)
import Cubical.HITs.Susp as S
open import SyntheticGeometry.BS3.Selected.Circle using (Real)
import SyntheticGeometry.BS3.Selected.SignedCarrierMotion as Signed
import SyntheticGeometry.BS3.Selected.CarrierNativeCaps as Native
import SyntheticGeometry.BS3.Selected.TwoPoleCaps as T
import SyntheticGeometry.BS3.Selected.TwoPoleCapSquares as Squares
import SyntheticGeometry.BS3.Selected.SquareEdges as E

module Reading (input : Signed.Info not) (A B : Type₀) (e : A ≃ B) where
  module N = Native.Reading input A B e

  north-cell : T.Caps N.C.boundary → Squares.North N.C.boundary
  north-cell c = c .fst .fst
  south-cell : T.Caps N.C.boundary → Squares.South N.C.boundary
  south-cell c = c .snd .fst

  read-north : Squares.North N.plane-boundary → Squares.North N.C.boundary
  read-north = E.mapped N.L.read2 (N.edge true) (N.edge false) (N.edge true) (N.edge false)
  read-south : Squares.South N.plane-boundary → Squares.South N.C.boundary
  read-south = E.mapped N.L.read2 (N.edge true) (N.edge false) (N.edge false) (N.edge true)

  composed : T.action N.L.read2 N.reader-mark N.plane-caps ≡ N.C.caps
  composed = T.action-compose N.P.P.plane N.L.read2 N.plane-mark N.reader-mark N.Source.circle-caps
    ∙ cong (λ p → T.action N.C.map p N.Source.circle-caps) N.reader-composition

  private
    mapped-plane = cong (T.action N.L.read2 N.reader-mark) N.plane-image
    north-old = Squares.north-action N.L.read2 N.edge N.plane-caps
    north-new = Squares.north-action N.L.read2 N.edge N.plane-native
    south-old = Squares.south-action N.L.read2 N.edge N.plane-caps
    south-new = Squares.south-action N.L.read2 N.edge N.plane-native

  north-action-naturality : cong north-cell mapped-plane ∙ north-new
    ≡ north-old ∙ cong read-north N.plane-north
  north-action-naturality = Square→compPath
    (λ t u → Squares.north-action N.L.read2 N.edge (N.plane-image t) u)

  south-action-naturality : cong south-cell mapped-plane ∙ south-new
    ≡ south-old ∙ cong read-south N.plane-south
  south-action-naturality = Square→compPath
    (λ t u → Squares.south-action N.L.read2 N.edge (N.plane-image t) u)

  north : cong north-cell N.from-common
    ≡ sym (cong north-cell composed) ∙ north-old
      ∙ cong read-north N.plane-north ∙ N.north-adjust
  north = congFunct north-cell N.common-to-read
      (Squares.replacement N.read-native N.north-square N.south-square)
    ∙ cong (_∙ N.north-square) (congFunct north-cell (sym composed) mapped-plane)
    ∙ sym (assoc (sym (cong north-cell composed)) (cong north-cell mapped-plane) N.north-square)
    ∙ cong (sym (cong north-cell composed) ∙_)
      (assoc (cong north-cell mapped-plane) north-new N.north-adjust
        ∙ cong (_∙ N.north-adjust) north-action-naturality
        ∙ sym (assoc north-old (cong read-north N.plane-north) N.north-adjust))

  south : cong south-cell N.from-common
    ≡ sym (cong south-cell composed) ∙ south-old
      ∙ cong read-south N.plane-south ∙ N.south-adjust
  south = congFunct south-cell N.common-to-read
      (Squares.replacement N.read-native N.north-square N.south-square)
    ∙ cong (_∙ N.south-square) (congFunct south-cell (sym composed) mapped-plane)
    ∙ sym (assoc (sym (cong south-cell composed)) (cong south-cell mapped-plane) N.south-square)
    ∙ cong (sym (cong south-cell composed) ∙_)
      (assoc (cong south-cell mapped-plane) south-new N.south-adjust
        ∙ cong (_∙ N.south-adjust) south-action-naturality
        ∙ sym (assoc south-old (cong read-south N.plane-south) N.south-adjust))

module Selected where
  module P = Reading Signed.literal-input Real Real (idEquiv Real)
  module N = Native.Selected

  north : cong P.north-cell N.from-common
    ≡ cong P.north-cell N.N.from-common ∙ N.to-north
  north = congFunct P.north-cell N.N.from-common
    (Squares.replacement N.N.native-caps N.to-north N.to-south)

  south : cong P.south-cell N.from-common
    ≡ cong P.south-cell N.N.from-common ∙ N.to-south
  south = congFunct P.south-cell N.N.from-common
    (Squares.replacement N.N.native-caps N.to-north N.to-south)
