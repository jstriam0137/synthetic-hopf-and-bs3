{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.UniversalSteenrodMilnorComposition where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; suc)
import Cubical.Data.List as L
import Cubical.Data.Vec as V
import HopfInvariantOne.Algebra.MilnorPolynomial as Milnor
import HopfInvariantOne.Geometry.ProjectiveMilnorCoproductPairing as Pair
import HopfInvariantOne.Geometry.UniversalRawSquareObservation as Raw
import HopfInvariantOne.Geometry.ProjectiveVectorInput as Inp
import HopfInvariantOne.Geometry.ProjectiveMilnorTensorTests as Tensor
import HopfInvariantOne.Geometry.TaggedExternalRead as R
import HopfInvariantOne.Geometry.ProjectivePrimitiveWordMatrix as Rows

module At (r : ℕ) where
  n = suc r
  module I = Inp.At r using (X; class; realizes)
  module T = Raw.At.Universal.T I.X n using (coordinates; module U)
  module C = T.U.C using (homogeneous-word; apply-square)
  module Obs = Raw.At.Universal I.X n using (observes)

  private
    compose : ∀ u v c → C.homogeneous-word (u L.++ v) c ≡ C.homogeneous-word u (C.homogeneous-word v c)
    compose L.[] v c = refl
    compose (a L.∷ u) v c = cong (C.apply-square a) (compose u v c)
  module Words (u v : L.List ℕ) where
    w = u L.++ v
    p = L.length w
    module P = Pair.At r p using (module E; module Cut)
    module Cut = P.Cut (L.length u) using (formula; module Tensor; outer; inner)
    degree-word = Raw.chron w
    composite = C.homogeneous-word u (T.U.generator v)
    raw : V.Vec ℕ n → R.Read T.U.Space
    raw hs = T.coordinates I.class (Tensor.test r hs)
    full-coproduct : (hs : V.Vec ℕ n) →
      R.read T.U.Space (raw hs) composite ≡ P.E.Vn.coeff degree-word .fst (Cut.Tensor.hom .fst (Milnor.coproduct .fst (Pair.monomial hs)))
    full-coproduct hs = cong (R.read T.U.Space (raw hs)) (sym (compose u v (n , T.U.fundamental)))
      ∙ Obs.observes I.class (Tensor.test r hs) w ∙ cong (λ c → R.read I.X (Tensor.test r hs) (Raw.word I.X degree-word c)) (sym I.realizes)
      ∙ Cut.formula degree-word hs

    module StableRow (j : Rows.At.Label r) where
      hs = Rows.At.key r j
      on-monomial = full-coproduct hs
