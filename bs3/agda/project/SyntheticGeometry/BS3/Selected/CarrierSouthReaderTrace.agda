{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=64 #-}
module SyntheticGeometry.BS3.Selected.CarrierSouthReaderTrace where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Data.Bool using (not)
import SyntheticGeometry.BS3.Selected.SignedCarrierMotion as Signed
import SyntheticGeometry.BS3.Selected.SquareRebaseInterchange as T
import SyntheticGeometry.BS3.Selected.CarrierSouthCoreTargetBinding as Core
import SyntheticGeometry.BS3.Selected.CarrierSouthScalarLeaves as Leaves
import SyntheticGeometry.BS3.Selected.CarrierSouthTargetComparison as Target
import SyntheticGeometry.BS3.Selected.ReaderTraceChain as Chain

module Reading (input : Signed.Info not) (A B : Type₀) (e : A ≃ B) (k : B) where
  module K = Core.Reading input A B e k
  module L = Leaves.Reading input A B e k
  module H = Target.Reading input A B e k
  open K using (module D; module C; module F; module Q; module Map; module Iterated; module Functor; module Assoc; module N; module S; module R; mapped-first; mapped-second; mapped-normalizer; first)

  module At (edge : T.Edge) where
    module V = L.At edge
    module O = Chain.Observation (V.trace {L.S.source} {L.S.finish})

    first-link = O.link (cong₂ D.compose C.comparison F.comparison) _
      (λ i j → V.raw i j ∙ V.frame i j)
    second-link = O.keep (cong (λ r → D.compose r (D.compose (Map.map Q.normalized) F.last))
      (Iterated.composition C.first))
    third-link = O.keep (cong (λ r → D.compose mapped-first (D.compose (Map.map r) F.last)) Q.comparison)
    fourth-link = O.keep (cong (λ r → D.compose mapped-first (D.compose r F.last))
      (Functor.composition Q.first Q.last))
    fifth-link = O.keep (cong (D.compose mapped-first)
      (sym (Assoc.associate mapped-second mapped-normalizer F.last)))
    sixth-link = O.link (cong (λ r → D.compose mapped-first (D.compose mapped-second r)) N.comparison) _
      (cong (cong (λ r → V.trace mapped-first ∙ (V.trace mapped-second ∙ r))) V.tail)
    seventh-link = O.keep (Assoc.associate mapped-first mapped-second S.native)
    eighth-link = O.keep (cong (λ r → D.compose r S.native) (sym (Functor.composition first Q.first)))
    ninth-link = O.link (cong (λ r → D.compose (Map.map r) S.native) R.comparison) _
      (cong (cong (λ r → cong (cong K.L.read2) r ∙ V.trace S.native)) V.chart)

    core = O.next first-link (O.next second-link (O.next third-link
      (O.next fourth-link (O.next fifth-link (O.next sixth-link (O.next seventh-link
        (O.next eighth-link (O.last ninth-link))))))))
    target = O.next (O.link K.comparison _ (O.compare core))
      (O.next (O.keep (sym L.S.comparison))
        (O.last (O.link (sym L.P.comparison) _ (cong sym V.plane))))

    comparison : cong V.trace H.comparison ≡ O.image target
    comparison = O.compare target
