{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SyntheticGeometry.BS3.Selected.CarrierNativeCaps where

-- Fixed native pole caps obtained from the complete common circle data.
-- Each change of endpoint square transports its actual cap along the
-- prescribed square path.  The resulting pair is independent of the
-- hemisphere parameter and retains the original circle caps.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Data.Sigma
open import Cubical.Data.Bool using (Bool; true; false; not)
import Cubical.HITs.Join as J
import Cubical.HITs.Susp as S
open import SyntheticGeometry.BS3.Selected.Circle using (Real)
import SyntheticGeometry.BS3.Selected.SignedCarrierMotion as Signed
import SyntheticGeometry.BS3.Selected.CarrierCommonCapData as Common
import SyntheticGeometry.BS3.Selected.CarrierPoleImage as Pole
import SyntheticGeometry.BS3.Selected.CarrierDirectLongitude as Direct
import SyntheticGeometry.BS3.Selected.EulerUniformSquare as U
import SyntheticGeometry.BS3.Selected.CanonicalPanel as Canonical
import SyntheticGeometry.BS3.Selected.TwoPoleCaps as T
import SyntheticGeometry.BS3.Selected.TwoPoleCapSquares as Squares
import SyntheticGeometry.BS3.Selected.SquareEdges as E
import SyntheticGeometry.BS3.Selected.FunctorialConcatenation as Functor

private
  variable ℓ : Level
  append-unit : {X : Type ℓ} {x y : X} (p : x ≡ y) {q : y ≡ y}
    → q ≡ refl → p ≡ p ∙ q
  append-unit p h = rUnit p ∙ cong (p ∙_) (sym h)

module Reading (input : Signed.Info not) (A B : Type₀) (e : A ≃ B) where
  module Source = Common.CircleSource input
  module C = Common.Common input A B e
  module P = Pole.Global input B
  module L = U.Longitude A B e

  plane-boundary : T.Boundary L.Native.Y
  plane-boundary = T.fixed (λ b → U.arc (J.inl b))
  plane-mark : T.post P.P.plane Source.circle-boundary ≡ plane-boundary
  plane-mark = T.fixed-path P.leg-mark
  plane-caps : T.Caps plane-boundary
  plane-caps = T.action P.P.plane plane-mark Source.circle-caps

  plane-north : plane-caps .fst .fst ≡ P.N.direct (J.inl true) (P.P.shared true)
  plane-north = Squares.north-action P.P.plane P.leg-mark Source.circle-caps ∙ P.image true
  plane-south : plane-caps .snd .fst ≡ P.N.direct (J.inl false) (P.P.shared false)
  plane-south = Squares.south-action P.P.plane P.leg-mark Source.circle-caps ∙ P.image false
  plane-native : T.Caps plane-boundary
  plane-native = Squares.replace plane-caps plane-north plane-south
  plane-image : plane-caps ≡ plane-native
  plane-image = Squares.replacement plane-caps plane-north plane-south

  edge : (b : Bool) → cong L.read2 (U.arc (J.inl b)) ≡ C.leg b
  edge b = L.edge (J.inl b)
  reader-mark : T.post L.read2 plane-boundary ≡ C.boundary
  reader-mark = T.fixed-path edge
  read-native : T.Caps C.boundary
  read-native = T.action L.read2 reader-mark plane-native

  private
    gauges : (b : Bool) → cong (cong L.read2) (P.leg-mark b) ∙ edge b ≡ C.reads b
    gauges b = sym (Functor.with-tail P.P.plane L.read2
      (J.push true b) (sym (J.push false b)) (sym (rUnit (C.leg b))))

  reader-composition : cong (T.post L.read2) plane-mark ∙ reader-mark ≡ C.marking
  reader-composition = T.fixed-compose (λ b → cong (cong L.read2) (P.leg-mark b)) edge
    ∙ cong T.fixed-path (funExt gauges)

  common-to-read : C.caps ≡ read-native
  common-to-read = sym
      (T.action-compose P.P.plane L.read2 plane-mark reader-mark Source.circle-caps
        ∙ cong (λ p → T.action C.map p Source.circle-caps) reader-composition)
    ∙ cong (T.action L.read2 reader-mark) plane-image

  native-north : Canonical.SquareAt {A = A} S.north
  native-north = E.mapped L.read2 (edge true) (edge false) (edge true ∙ refl)
    (edge false ∙ cong S.merid (L.reflected (J.inl true) ∙ refl))
    (P.N.direct (J.inl true) (P.P.shared true))
  native-south : Canonical.SquareAt {A = A} S.south
  native-south = E.mapped L.read2 (edge true) (edge false) (edge false ∙ refl)
    (edge true ∙ cong S.merid (L.reflected (J.inl false) ∙ refl))
    (P.N.direct (J.inl false) (P.P.shared false))

  private
    north-tail : L.reflected (J.inl true) ∙ refl ≡ refl
    north-tail = sym (rUnit (refl ∙ refl)) ∙ sym (rUnit refl)
    south-tail : L.reflected (J.inl false) ∙ refl ≡ refl
    south-tail = sym (rUnit (refl ∙ refl)) ∙ sym (rUnit refl)

  north-adjust : E.mapped L.read2 (edge true) (edge false) (edge true) (edge false)
      (P.N.direct (J.inl true) (P.P.shared true)) ≡ native-north
  north-adjust t = E.mapped L.read2 (edge true) (edge false)
      (rUnit (edge true) t)
      (append-unit (edge false) (cong (cong S.merid) north-tail) t)
      (P.N.direct (J.inl true) (P.P.shared true))
  south-adjust : E.mapped L.read2 (edge true) (edge false) (edge false) (edge true)
      (P.N.direct (J.inl false) (P.P.shared false)) ≡ native-south
  south-adjust t = E.mapped L.read2 (edge true) (edge false)
      (rUnit (edge false) t)
      (append-unit (edge true) (cong (cong S.merid) south-tail) t)
      (P.N.direct (J.inl false) (P.P.shared false))

  north-square : read-native .fst .fst ≡ native-north
  north-square = Squares.north-action L.read2 edge plane-native ∙ north-adjust
  south-square : read-native .snd .fst ≡ native-south
  south-square = Squares.south-action L.read2 edge plane-native ∙ south-adjust

  native-caps : T.Caps C.boundary
  native-caps = Squares.replace read-native north-square south-square
  from-common : C.caps ≡ native-caps
  from-common = common-to-read ∙ Squares.replacement read-native north-square south-square

module Selected where
  module N = Reading Signed.literal-input Real Real (idEquiv Real)
  to-north : N.native-north ≡ Direct.direct S.north
  to-north = Direct.Hemisphere.image-to-longitude S.north S.north
  to-south : N.native-south ≡ Direct.direct S.south
  to-south = Direct.Hemisphere.image-to-longitude S.north S.south

  to-north-independent : (k : Real)
    → Direct.Hemisphere.image-to-longitude k S.north ≡ to-north
  to-north-independent k = refl
  to-south-independent : (k : Real)
    → Direct.Hemisphere.image-to-longitude k S.south ≡ to-south
  to-south-independent k = refl

  caps : T.Caps N.C.boundary
  caps = Squares.replace N.native-caps to-north to-south
  from-common : N.C.caps ≡ caps
  from-common = N.from-common ∙ Squares.replacement N.native-caps to-north to-south

  north-cap : Direct.direct S.north ≡ Canonical.north
  north-cap = caps .fst .snd
  south-cap : Direct.direct S.south ≡ Canonical.south
  south-cap = caps .snd .snd
