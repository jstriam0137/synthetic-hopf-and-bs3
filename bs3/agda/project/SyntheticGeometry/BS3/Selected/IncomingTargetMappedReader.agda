{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=8 #-}
module SyntheticGeometry.BS3.Selected.IncomingTargetMappedReader where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Data.Bool using (Bool; not)
import Cubical.HITs.Join as J
import Cubical.HITs.Susp as S
import SyntheticGeometry.BS3.Selected.SignedCarrierMotion as Signed
import SyntheticGeometry.BS3.Selected.CarrierReflectedPoleMappedFace as Mapped
import SyntheticGeometry.BS3.Selected.CarrierEdgeProjection as Edge
import SyntheticGeometry.BS3.Selected.PairReflectionCoherence as Pair
import SyntheticGeometry.BS3.Selected.EulerUniformSquare as U
import SyntheticGeometry.BS3.Selected.IncomingTargetReader as Reader
open import SyntheticGeometry.BS3.Selected.Circle using (Real)

module Reading (input : Signed.Info not) (B : Type₀) (e : Real ≃ B) (k : B) (b : Bool) where
  module M = Mapped.Motion input B e k b using (module F; module G; module P; module At; module L)
  module O = Edge.Motion.At input B k (J.inl (not b)) using (out-map)
  module I = Edge.Motion.At input B k (J.inl b) using (inc-map)

  module At (s : M.G.Mark) (source : s ≡ M.P.source ∙ refl) where
    module C = Reader.Canonical (cong M.F.chart) U.arc (cong M.L.read2) M.L.read S.merid M.L.edge
      (J.inl (not b)) M.P.source s source O.out-map I.inc-map M.P.end
      (Pair.natural M.F.chart M.P.p M.P.r) using (compare; module F; module B)

    compare : M.At.Calculation.simple s source ≡ C.F.word
    compare = C.compare
