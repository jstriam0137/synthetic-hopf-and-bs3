{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=64 #-}
module SyntheticGeometry.BS3.Selected.CarrierSouthScalarTargetBeta where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Data.Bool using (Bool; true; false; not)
open import Cubical.Data.Sigma using (fst)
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
  module H = Target.Reading input A B e k using (core; plane; projection)
  module E = Scalar.Reading input A B e k using (module At)
  projected : (j : T.Edge) → cong (λ f → f j) (fst H.core)
    ≡ cong (λ f → f j) (fst H.plane)
  projected j = cong (cong (λ frame → frame j)) H.projection

  -- Evaluate the trace of the target comparison at an arbitrary edge.
  -- The frame path computes on constructors. Only the final identification
  -- of the two packed forms needs to see which edge was selected.
  private
    module At (edge : T.Edge) where
      module V = Trace.Reading.At input A B e k edge
        using (module O; first-link; second-link; third-link; fourth-link; fifth-link;
          sixth-link; seventh-link; eighth-link; ninth-link; core; target; comparison)
      module Word = Scalar.Reading.At input A B e k edge
        using (a; b; n; u; v; w; norm; change; d; δ)
      module Obs = Leaves.Reading.At input A B e k edge using (trace; plane)
      module S = TargetData.Reading input A B e k using (comparison)
      open V.O.Link using (after)
      g : Path (Join.join Bool (Join.join Bool B)) (Join.inl true) (Join.inl false)
        → Path (Susp.Susp (Susp.Susp A)) Susp.north Susp.south
      g = cong (Scalar.Reading.L.read2 input A B e k)

      module PS = PackedScalar.Construction g Word.a Word.b Word.n Word.u Word.norm Word.v Word.w Word.change Word.d
        using (packed-word; expansion)

      packed-links : Parallel (V.O.image V.core)
      packed-links = Packed.pack9
        (after V.first-link) (after V.second-link) (after V.third-link)
        (after V.fourth-link) (after V.fifth-link) (after V.sixth-link)
        (after V.seventh-link) (after V.eighth-link) (after V.ninth-link)
      assemble : V.O.image V.core ≡ packed-links
      assemble = Packed.Chain.pack-nine Obs.trace
        V.first-link V.second-link V.third-link V.fourth-link V.fifth-link V.sixth-link
        V.seventh-link V.eighth-link V.ninth-link

      -- The endpoint of the plane comparison is the third observed
      -- link. Using that endpoint here leaves the frame path open.
      packed : Parallel (V.O.image V.target)
      packed = Packed.pack3 packed-links (sym (cong Obs.trace S.comparison)) (sym (Obs.plane i1))

      encode : projected edge ≡ packed
      encode = V.comparison
        ∙ sym (Packed.expand3 (V.O.image V.core) (sym (cong Obs.trace S.comparison)) (sym (Obs.plane i1)))
        ∙ cong (λ p → Packed.pack3 p (sym (cong Obs.trace S.comparison)) (sym (Obs.plane i1))) assemble

      decode : PS.packed-word Word.δ ≡ E.At.word edge
      decode = PS.expansion Word.δ

  top : projected T.top ≡ E.At.word T.top
  top = At.encode T.top ∙ At.decode T.top

  bottom : projected T.bottom ≡ E.At.word T.bottom
  bottom = At.encode T.bottom ∙ At.decode T.bottom

  outgoing : projected T.outgoing ≡ E.At.word T.outgoing
  outgoing = At.encode T.outgoing ∙ At.decode T.outgoing

  incoming : projected T.incoming ≡ E.At.word T.incoming
  incoming = At.encode T.incoming ∙ At.decode T.incoming
