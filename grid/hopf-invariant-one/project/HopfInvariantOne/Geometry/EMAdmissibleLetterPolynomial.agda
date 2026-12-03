{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.EMAdmissibleLetterPolynomial where

-- Evaluation intertwines the literal old-space polynomial monomials
-- and the actual source mask classes used by the join.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_)
open import Cubical.Data.Nat.Order using (_≤_)
open import Cubical.Data.Bool using (true; false)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Sigma using (_×_)
import Cubical.Data.Vec.Base as V
import Cubical.Data.Vec.Properties as VP
import Cubical.Data.FinData.Base as F
import Cubical.HITs.FreeComMonoids.Base as FCM
open import HopfInvariantOne.Algebra.ExteriorSquarefreeBasis using (Mask)
open import HopfInvariantOne.Algebra.PrimitiveBinaryCobarTable using (weight)
open import HopfInvariantOne.Algebra.AdmissibleWords using (Strict)
open import HopfInvariantOne.Algebra.CubicFrobenius using (twoPower)
import HopfInvariantOne.Algebra.SquarefreeMonomialProduct as Product
import HopfInvariantOne.Algebra.MayMonomialWeight as Mult
open import HopfInvariantOne.Algebra.AdmissiblePolynomialWindow using (discrete-strict)
import HopfInvariantOne.Geometry.EMAdmissibleCoproductMatrix as Core
import HopfInvariantOne.Serre.BorelEMMonomialValues as Mon
import HopfInvariantOne.SteenrodSource.CohomologyCartan as Cartan

module At (n : ℕ) where
  module H = Core.At n using (Letter; value; degrees; classes; module W; module S)
  module A = Mon.At H.W.X using (tag; raw; convert; evaluate; power; module P)
  module C = Cartan.Construction H.W.X using (cupH⁺-source)
  module Fm = Product.At (Strict n)
  module Pw = Mult.Construction (Strict n) (discrete-strict n) (λ _ → 0) using (power)
  variable-value : Strict n → A.P.Class
  variable-value v = H.W.U.generator (v .fst)
  eval : Fm.Monomial → A.P.Class
  eval = A.evaluate variable-value
  leaf : H.Letter → Fm.Monomial
  leaf (v , r) = Pw.power FCM.⟦ v ⟧ (twoPower r)
  powers : ∀ v r → A.power r (variable-value v) ≡ eval (Pw.power FCM.⟦ v ⟧ r)
  powers v zero = refl
  powers v (suc r) = cong (A.raw (variable-value v)) (powers v r)
  raw : ∀ {l} (ls : V.Vec H.Letter l) (m : Mask l) →
    (weight (H.degrees ls) m , H.S.product (H.degrees ls) (H.classes ls) m) ≡ eval (Fm.product m (λ i → leaf (V.lookup i ls)))
  raw V.[] tt = refl
  raw (j V.∷ js) (false , ms) = raw js ms
  raw ((v , r) V.∷ js) (true , ms) = cong (A.tag (p + q)) (C.cupH⁺-source p q x y) ∙ sym (A.convert (p , x) (q , y))
    ∙ cong₂ A.raw (powers v (twoPower r)) (raw js ms)
    where
    p = H.value (v , r) .fst
    q = weight (H.degrees js) ms
    x = H.value (v , r) .snd
    y = H.S.product (H.degrees js) (H.classes js) ms
