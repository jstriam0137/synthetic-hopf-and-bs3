{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.StableMilnorBarSingleEvaluation where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Nat using (ℕ; zero; suc)
open import Cubical.Data.Nat.Order using (_<_)
import Cubical.Data.List as L
import Cubical.Data.Vec as V
import Cubical.Data.FinData as F
open import Cubical.Algebra.CommRing
import HopfInvariantOne.Algebra.MilnorFullCofaces as Full
import HopfInvariantOne.Algebra.MilnorProjectiveMonomialShapes as Shapes
import HopfInvariantOne.Algebra.MilnorWordBlockSlots as Order
import HopfInvariantOne.Algebra.ProjectiveMilnorWordVariables as Vars
import HopfInvariantOne.Geometry.StableProjectiveMilnorReaders as Readers
import HopfInvariantOne.Geometry.ProjectiveMilnorWordCoefficients as Geom
import HopfInvariantOne.Geometry.ProjectiveWordTensorPairing as Pair
import HopfInvariantOne.Geometry.StableMilnorCobarWordFaces as Faces
import HopfInvariantOne.Geometry.UniversalSteenrodMilnorComposition as Ops
import HopfInvariantOne.Geometry.UniversalRawSquareObservation as Raw
import HopfInvariantOne.Geometry.ProjectiveMilnorTensorTests as Tensor
import HopfInvariantOne.Geometry.TaggedExternalRead as R

module At (k d : ℕ) (window : d < suc k) where
  module C = Readers.InWindow k d window using (module Milnor; module M; label; multiplicity)
  module S = Shapes.At 1 using (module P; module B; module R; ξ; reconstruct; product; represents)
  module O = Ops.At k using (module T; module I; module Obs)
  key : C.Milnor.Exponents → Vars.Grade (suc k)
  key r = C.M.key (C.label (Iso.fun C.Milnor.iso r))
  row : C.Milnor.Exponents → S.P.DigitsBySlot
  row r _ = r .fst , r .snd .fst
  native : C.Milnor.Exponents → Full.C 1 .fst
  native r = S.B.monomial-value (S.P.encode (row r))
  private
    realize : ∀ r → native r ≡ S.product F.zero (key r)
    realize r = cong S.B.monomial-value (S.reconstruct (λ _ → suc k) (λ _ → key r) (row r) (λ _ → C.multiplicity r))
      ∙ S.R.·IdR _ ∙ S.represents F.zero (key r)
  module Test (p : ℕ) where
    module Z = Faces.At p using (Blocks; module Test; module Read; module A)
    module E = Geom.At.InLength k p using (module Seq)
    module Single = Pair.Single k p using (module S; product; geometric)
    blocks : Z.Blocks 1
    blocks _ = Order.clock p
    private
      module T = Z.Test blocks
      as-product : ∀ {m} (hs : Vars.Grade m) → T.hom .fst (S.product F.zero hs) ≡ E.Seq.Q.product Single.S.value hs
      as-product V.[] = IsCommRingHom.pres1 (T.hom .snd)
      as-product (h V.∷ hs) = IsCommRingHom.pres· (T.hom .snd) (S.ξ F.zero h) (S.product F.zero hs)
        ∙ cong₂ Z.A._·_ (T.ξ-image F.zero h) (as-product hs)
    coefficient : ∀ v r → Z.Read.reader v blocks .fst (native r) ≡ Geom.At.observe k v (key r)
    coefficient v r = cong (Vars.At.coeff p v .fst)
      (cong (T.hom .fst) (realize r) ∙ as-product (key r) ∙ sym (Single.product (key r)))
      ∙ sym (Single.geometric v (key r))
  on-word : ∀ w r → R.read O.T.U.Space (C.M.raw (C.label (Iso.fun C.Milnor.iso r))) (O.T.U.generator w)
    ≡ Faces.At.Read.reader (L.length w) (Raw.chron w) (Test.blocks (L.length w)) .fst (native r)
  on-word w r = O.Obs.observes O.I.class (Tensor.test k (key r)) w
    ∙ cong (λ c → R.read O.I.X (Tensor.test k (key r)) (Raw.word O.I.X (Raw.chron w) c)) (sym O.I.realizes)
    ∙ sym (Test.coefficient (L.length w) (Raw.chron w) r)
