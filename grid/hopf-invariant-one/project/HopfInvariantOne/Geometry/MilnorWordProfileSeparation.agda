{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.MilnorWordProfileSeparation where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.Data.Nat.Order using (≤-refl)
open import Cubical.Data.Bool using (Bool; false; _and_; and-zeroʳ)
open import Cubical.Relation.Nullary using (¬_)
import Cubical.Data.FinData.Base as F
import Cubical.Data.List as L
import HopfInvariantOne.Algebra.MilnorMultidegreeBasis as M
import HopfInvariantOne.Algebra.MilnorRowConcatenation as Cat
import HopfInvariantOne.Geometry.StableMilnorBarCoordinates as A
import HopfInvariantOne.Geometry.StableMilnorBarSingleEvaluation as Single
import HopfInvariantOne.Geometry.StableMilnorBarCupEvaluation as Cup
import HopfInvariantOne.Geometry.StableMilnorCobarWordFaces
import HopfInvariantOne.Geometry.StableMilnorOffDegree as Off
import HopfInvariantOne.Geometry.StableNormalizedBarWordPairing as B
import HopfInvariantOne.Geometry.StableNormalizedMilnorBarTerms as Terms
import HopfInvariantOne.Geometry.UniversalRawSquareObservation as Raw

profile : (ss : L.List A.Slot) → F.Fin (L.length ss) → ℕ
profile ss j = A.Slot.d (Terms.slot ss j)

vanishes : (ss : L.List A.Slot) (ws : B.Words ss) (q : F.Fin (L.length ss) → ℕ) (r : M.At.Rows (L.length ss) q)
  (i : F.Fin (L.length ss)) → ¬ (profile ss i ≡ q i) →
    B.Read.χ ss ws .fst (Cat.At.polynomial (L.length ss) (M.At.shape (L.length ss) q r)) ≡ false
vanishes (s L.∷ ss) (w , ws) q r i ne = cong (B.Read.χ (s L.∷ ss) (w , ws) .fst) (sym Pieces.split)
  ∙ P.full (Raw.chron (w .fst)) (B.grade ss ws) (Cat.At.polynomial 1 Pieces.head) (Cat.At.polynomial (L.length ss) Pieces.tail)
  ∙ absent i ne
  where
  module Pieces = Cat.More (L.length ss) (M.At.shape (suc (L.length ss)) q r) using (head; tail; split)
  module K = Single.At (suc (q F.zero)) (suc (q F.zero)) ≤-refl using (module Test; native)
  module P = Cup.At.Product (L.length (w .fst)) (B.size ss ws) 1 (L.length ss) (K.Test.blocks (L.length (w .fst))) (B.blocks ss ws)
  a b : Bool
  a = HopfInvariantOne.Geometry.StableMilnorCobarWordFaces.At.Read.reader (L.length (w .fst)) (Raw.chron (w .fst)) (K.Test.blocks (L.length (w .fst))) .fst (K.native (r F.zero))
  b = B.Read.χ ss ws .fst (Cat.At.polynomial (L.length ss) Pieces.tail)
  absent : (j : F.Fin (suc (L.length ss))) → ¬ (profile (s L.∷ ss) j ≡ q j) → a and b ≡ false
  absent F.zero neq = cong (_and b) (Off.At.vanishes (suc (q F.zero)) (suc (q F.zero)) ≤-refl (w .fst) (r F.zero)
    (λ e → neq (Cubical.Data.Nat.injSuc (sym (w .snd) ∙ e))))
  absent (F.suc j) neq = cong (a and_) (vanishes ss ws (λ k → q (F.suc k)) (λ k → r (F.suc k)) j neq) ∙ and-zeroʳ a
