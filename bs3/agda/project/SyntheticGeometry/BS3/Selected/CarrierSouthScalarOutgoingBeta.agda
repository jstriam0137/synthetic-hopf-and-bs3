{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=64 #-}
module SyntheticGeometry.BS3.Selected.CarrierSouthScalarOutgoingBeta where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Data.Bool using (Bool; true; false; not)
import Cubical.HITs.Join as Join
import Cubical.HITs.Susp as Susp
import SyntheticGeometry.BS3.Selected.SignedCarrierMotion as Signed
import SyntheticGeometry.BS3.Selected.SquareRebaseInterchange as T
import SyntheticGeometry.BS3.Selected.CarrierSouthReaderTrace as Trace
import SyntheticGeometry.BS3.Selected.CarrierSouthScalarTargetWord as Scalar
import SyntheticGeometry.BS3.Selected.CarrierSouthScalarLeaves as Leaves
import SyntheticGeometry.BS3.Selected.CarrierSouthTargetComparison as Target
import SyntheticGeometry.BS3.Selected.CarrierSouthTargetReadingData as TargetData

import SyntheticGeometry.BS3.Selected.PackedReaderWords as Packed
import SyntheticGeometry.BS3.Selected.PackedScalarReaderWord as PackedScalar
open import SyntheticGeometry.BS3.Selected.ReaderTraceChain using (Parallel)

module Reading (input : Signed.Info not) (A B : Type₀) (e : A ≃ B) (k : B) where
  private
    module V = Trace.Reading.At input A B e k T.outgoing
      using (module O; first-link; second-link; third-link; fourth-link; fifth-link;
        sixth-link; seventh-link; eighth-link; ninth-link; core; target; comparison)
    module E = Scalar.Reading.At input A B e k T.outgoing
      using (a; b; n; u; v; w; norm; change; d; δ; word; module W)
    module W = E.W using (native; plane)
    module Obs = Leaves.Reading.At input A B e k T.outgoing using (trace)
    module H = Target.Reading input A B e k using (comparison)
    module S = TargetData.Reading input A B e k using (comparison)
    open V.O.Link using (after)
    g : Path (Join.join Bool (Join.join Bool B)) (Join.inl true) (Join.inl false)
      → Path (Susp.Susp (Susp.Susp A)) Susp.north Susp.south
    g = cong (Scalar.Reading.L.read2 input A B e k)

    module PS = PackedScalar.Construction g E.a E.b E.n E.u E.norm E.v E.w E.change E.d
      using (packed-core; packed-word; expansion)

    middle : cong Obs.trace S.comparison ≡ cong (λ r → cong g r ∙ W.native) E.δ
    middle = refl

    packed-links : Parallel (V.O.image V.core)
    packed-links = Packed.pack9 (after V.first-link) (after V.second-link) (after V.third-link) (after V.fourth-link) (after V.fifth-link) (after V.sixth-link) (after V.seventh-link) (after V.eighth-link) (after V.ninth-link)
    assemble : V.O.image V.core ≡ packed-links
    assemble = Packed.Chain.pack-nine Obs.trace V.first-link V.second-link V.third-link V.fourth-link V.fifth-link V.sixth-link V.seventh-link V.eighth-link V.ninth-link
    calibrate : packed-links ≡ PS.packed-core
    calibrate = Packed.congruent9 refl refl refl refl refl refl refl refl refl

    packed-target : Parallel (V.O.image V.target)
    packed-target = Packed.pack3 (V.O.image V.core) (sym (cong Obs.trace S.comparison)) (sym W.plane)
    outer : V.O.image V.target ≡ packed-target
    outer = sym (Packed.expand3 (V.O.image V.core) (sym (cong Obs.trace S.comparison)) (sym W.plane))

    encoded : packed-target ≡ PS.packed-word E.δ
    encoded i = Packed.pack3 ((assemble ∙ calibrate) i) (sym (middle i)) (sym W.plane)

  comparison : cong Obs.trace H.comparison ≡ E.word
  comparison = V.comparison ∙ outer ∙ encoded ∙ PS.expansion E.δ
