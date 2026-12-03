{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.ProjectiveMilnorTensorTests where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; suc; zero; discreteℕ)
open import Cubical.Data.Bool using (true; false; Bool; _and_; and-zeroʳ)
open import Cubical.Data.Vec.Base as V using (Vec; []; _∷_)
open import Cubical.Data.Vec.Properties using (module VecPath)
open import Cubical.Data.Empty as Empty using (⊥)
open import Cubical.Relation.Nullary using (yes; no; ¬_)
open import HopfInvariantOne.Algebra.MilnorProjection using (twoPower)
import HopfInvariantOne.Algebra.MilnorProjectiveScalars as RP
import HopfInvariantOne.Geometry.ProjectiveDyadicCoordinate as Coordinate
import HopfInvariantOne.Geometry.ProjectiveVectorProducts as Product
open import HopfInvariantOne.Geometry.ProjectivePowerCoordinates using (Product)
import HopfInvariantOne.Geometry.ProjectiveExternalCartanConvolution as Conv
open import HopfInvariantOne.Geometry.ProjectivePairingDefinition using (pair)
import HopfInvariantOne.Geometry.ProjectivePairingProductLaw as Pair
import HopfInvariantOne.Geometry.TaggedExternalRead as R

single : ℕ → R.Read RP.X
single h = Coordinate.At.ρ zero (h ∷ [])
test : (r : ℕ) → Vec ℕ (suc r) → R.Read (Product r)
test zero (h ∷ []) = single h
test (suc r) (h ∷ hs) = pair zero (Product r) (test r hs) (single h)

module At (r : ℕ) (hs : Vec ℕ (suc r)) where
  module C = Coordinate.At r hs using (read; ρ; same; other)
  term : Vec ℕ (suc r) → R.Class (Product r)
  term xs = Product.product r (Product.exponents r xs)
  raw : Vec ℕ (suc r) → Bool
  raw xs = R.read (Product r) (test r hs) (term xs)
  marked : ∀ xs → C.read xs ≡ R.read (Product r) C.ρ (term xs)
  marked xs = cong (R.read (Product r) C.ρ) (Product.represents r xs)
private
  reduce : ∀ r h hs j js → At.raw (suc r) (h ∷ hs) (j ∷ js) ≡ At.raw r hs js and At.raw zero (h ∷ []) (j ∷ [])
  reduce r h hs j js = cong (R.read (Product (suc r)) (test (suc r) (h ∷ hs))) (sym (Conv.At.converts (Product r) RP.X u v))
    ∙ Pair.law zero (Product r) (test r hs) (single h) u v
    where
    u = At.term r hs js
    v = twoPower j , RP.gen (twoPower j)
  single-same : ∀ h → At.raw zero (h ∷ []) (h ∷ []) ≡ true
  single-same h = sym (At.marked 0 _ _) ∙ At.C.same 0 _
  single-other : ∀ h j → ¬ ((j ∷ []) ≡ (h ∷ [])) → At.raw zero (h ∷ []) (j ∷ []) ≡ false
  single-other h j ne = sym (At.marked zero _ _) ∙ At.C.other zero _ _ ne
same : ∀ r hs → At.raw r hs hs ≡ true
same zero (h ∷ []) = single-same h
same (suc r) (h ∷ hs) = reduce r h hs h hs ∙ cong₂ _and_ (same r hs) (single-same h)
other : ∀ r hs xs → ¬ (xs ≡ hs) → At.raw r hs xs ≡ false
other zero (h ∷ []) (j ∷ []) ne = single-other h j ne
other (suc r) (h ∷ hs) (j ∷ js) ne = reduce r h hs j js ∙ proof
  where
  proof : At.raw r hs js and At.raw zero (h ∷ []) (j ∷ []) ≡ false
  proof with VecPath.discreteA→discreteVecA discreteℕ (suc r) js hs
  ... | no n = cong (_and At.raw zero (h ∷ []) (j ∷ [])) (other r hs js n)
  ... | yes e = cong (At.raw r hs js and_) (single-other h j (λ h' → ne (cong₂ _∷_ (cong V.head h') e)))
    ∙ and-zeroʳ _
matches : ∀ r hs xs → At.C.read r hs xs ≡ At.raw r hs xs
matches r hs xs with VecPath.discreteA→discreteVecA discreteℕ (suc r) xs hs
... | no ne = At.C.other r hs xs ne ∙ sym (other r hs xs ne)
... | yes e = cong (At.C.read r hs) e ∙ At.C.same r hs ∙ sym (cong (At.raw r hs) e ∙ same r hs)
