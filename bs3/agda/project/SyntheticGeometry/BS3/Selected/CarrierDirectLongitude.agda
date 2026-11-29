{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SyntheticGeometry.BS3.Selected.CarrierDirectLongitude where

-- The direct column normalizer reads the same complete native longitude.
-- The comparison is uniform in the last axis and retains the selected
-- signed motion, its literal input, and the current public coordinate.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.HLevels
open import Cubical.Data.Sigma
open import Cubical.Data.Bool using (Bool)
import Cubical.HITs.Join as J
import Cubical.HITs.Susp as S
open import SyntheticGeometry.BS3.Selected.Circle using (Real; C)
import SyntheticGeometry.BS3.Selected.SignedCarrierMotion as Signed
import SyntheticGeometry.BS3.Selected.CarrierLongitude as Column
import SyntheticGeometry.BS3.Selected.ColumnNormalization as Normalization
import SyntheticGeometry.BS3.Selected.ProjectiveSweep as Sweep
import SyntheticGeometry.BS3.Selected.CarrierPanelImage as Image
import SyntheticGeometry.BS3.Selected.CarrierPanel as Panel
import SyntheticGeometry.BS3.Selected.EulerUniformSquare as U
import SyntheticGeometry.BS3.Selected.EulerUniformSpecialization as Actual
import SyntheticGeometry.BS3.Selected.CanonicalPanel as Canonical
import SyntheticGeometry.BS3.Selected.SquareEdges as E
open import SyntheticGeometry.BS3.Selected.BRLongitudeHemisphere using (Interval)

module Native (B : Type₀) where
  module N = Normalization.Construction Signed.literal-input B
  module P = N.P
  module L = Column.Construction Signed.literal-input B

  native-to-direct : (q : U.Transverse.Q B)
    → U.Transverse.native B q ≡ N.direct q (L.P.columns q)
  native-to-direct q =
    Signed.signed U.Actual.flip (U.Transverse.sign B) Signed.actual-input B q
    ∙ L.literal-native q ∙ N.comparison q (L.P.columns q)

module Reading (A B : Type₀) (e : A ≃ B) where
  module L = U.Longitude A B e
  module N = Native B

  at-input : (s : S.Susp A) (q : L.Native.Q) → L.read q ≡ s
    → Canonical.SquareAt s
  at-input s q cal = E.mapped L.read2 (L.edge (J.inl true)) (L.edge (J.inl false))
    (L.edge q ∙ cong S.merid cal)
    (L.edge (L.Native.mirror q) ∙ cong S.merid (L.reflected q ∙ cong S.invSusp cal))
    (N.N.direct q (N.L.P.columns q))
    where open import Cubical.Data.Bool using (true; false)

  native-at-input : (s : S.Susp A) (q : L.Native.Q) (cal : L.read q ≡ s)
    → L.at-input s q cal ≡ at-input s q cal
  native-at-input s q cal = cong
    (E.mapped L.read2 (L.edge (J.inl true)) (L.edge (J.inl false))
      (L.edge q ∙ cong S.merid cal)
      (L.edge (L.Native.mirror q) ∙ cong S.merid (L.reflected q ∙ cong S.invSusp cal)))
    (N.native-to-direct q)
    where open import Cubical.Data.Bool using (true; false)

  input-independent : (s : S.Susp A) (q r : L.Native.Q)
    (cq : L.read q ≡ s) (cr : L.read r ≡ s)
    → at-input s q cq ≡ at-input s r cr
  input-independent s q r cq cr = cong (λ v → at-input s (v .fst) (v .snd))
    (isContr→isProp (L.read-equivalence .snd .equiv-proof s) (q , cq) (r , cr))

  longitude : (s : S.Susp A) → Canonical.SquareAt s
  longitude s = at-input s (L.input s) (L.input-read s)
  native-longitude : (s : S.Susp A) → L.longitude s ≡ longitude s
  native-longitude s = native-at-input s (L.input s) (L.input-read s)

module Diagonal = Reading Real Real (idEquiv Real)
direct : (s : C) → Canonical.SquareAt s
direct = Diagonal.longitude

to-actual : (s : C) → direct s ≡ Actual.actual-longitude s
to-actual s = sym (Diagonal.native-longitude s) ∙ Actual.actual-coordinate s

module Hemisphere (k : Real) where
  module Source = Panel.Motion Signed.literal-input
  module Chart = Source.Chart Real Real (idEquiv Real) k
  module I = Image.Reading Signed.literal-input Real Real (idEquiv Real) k

  image-to-longitude : (i : Interval) → I.At.native i ≡ direct (Canonical.chamber k i)
  image-to-longitude i = Diagonal.input-independent (Canonical.chamber k i)
    (Chart.value i) (Diagonal.L.input (Canonical.chamber k i))
    (Chart.value-read i) (Diagonal.L.input-read (Canonical.chamber k i))

