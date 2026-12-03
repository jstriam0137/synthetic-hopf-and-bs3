{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.ProjectiveLabeledVector where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (zero; suc)
open import Cubical.Data.Vec.Base using (Vec; []; _∷_)
open import HopfInvariantOne.Algebra.ProjectiveLeadingCartanStep using (Heights)
import HopfInvariantOne.Geometry.ProjectiveMonomialCartan as M

monomial : ∀ {L r} → Vec L (suc r) → Heights (suc r) → M.Monomial L
monomial {r = zero} (l ∷ []) (h ∷ []) = M.single l h
monomial {r = suc r} (l ∷ ls) (h ∷ hs) = M.append (monomial ls hs) l h
