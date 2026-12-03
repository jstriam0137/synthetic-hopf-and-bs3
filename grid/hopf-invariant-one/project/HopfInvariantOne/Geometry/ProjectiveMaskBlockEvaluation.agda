{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.ProjectiveMaskBlockEvaluation where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Algebra.AbGroup.Base
open import HopfInvariantOne.Algebra.AugmentedTensorContraction using (Scalars)
import HopfInvariantOne.Geometry.ProjectivePrimitiveWordMatrix as Words
import HopfInvariantOne.Geometry.ProjectiveMaskInput as Mask
import HopfInvariantOne.Geometry.ProjectiveBlockCoproduct as Cup

module At (k D b : ℕ) where
  private module W = Words.At k using (X; module I)
  module M = Mask.At k D using (ks; values; primitives; mask; module H; module P)
  module C = Cup.At W.X M.H.Fd.n W.I.class b using (module Iu; module E; module Read; single; natural; combined; splits)
  module R = C.Read Scalars using (module R)
  module T = R.R.H using (Coordinates; read)
  block = C.E.local M.ks (C.single M.ks M.values)
  abstract
    evaluation : (ρ : T.Coordinates) (t : ℕ) (a : M.P.C.Slice t) →
      ρ t .fst (C.Iu.pull b t .fst (M.P.value t a)) ≡
      C.E.Rte.fold (a .fst) Scalars (λ r → T.read ρ (C.E.Bp.external b (block (a .fst) r)))
    evaluation ρ t a = cong (T.read ρ) (cong (C.Iu.graded b) (M.mask t a)
      ∙ C.natural M.ks M.values (a .fst))
      ∙ R.R.expansion ρ M.ks (C.combined M.ks M.values) (C.single M.ks M.values)
        (C.splits M.ks M.values M.primitives) (a .fst)
