{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Algebra.MilnorRowConcatenation where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; zero; suc)
import Cubical.Data.FinData.Base as F
import Cubical.Data.List as L
import Cubical.HITs.FreeComMonoids.Base as FC
open import Cubical.Algebra.CommRing
import HopfInvariantOne.Algebra.MilnorPolynomial as M
import HopfInvariantOne.Algebra.MilnorConcatenation as Cat
import HopfInvariantOne.Algebra.MilnorFullCofaces as Full
import HopfInvariantOne.Algebra.MilnorSlotExponentPresentation as Present
import HopfInvariantOne.Algebra.PolynomialMonomials as Poly

module At (n : ℕ) where
  module P = Present.At n
  module Mv = Poly.Construction P.W.Variable
    using (Monomial; monomial-value; encode; decode; decode-encode; decode-additive)
  module R = CommRingStr (Full.C n .snd)
  polynomial : P.DigitsBySlot → Full.C n .fst
  polynomial r = Mv.monomial-value (P.encode r)

module Rename (n m : ℕ) (f : F.Fin n → F.Fin m) where
  module A = At n
  module B = At m
  h = M.renameSlots f
  private
    power : ∀ s j k → h .fst (A.Mv.monomial-value (A.P.M.power FC.⟦ s , j ⟧ k))
      ≡ B.Mv.monomial-value (B.P.M.power FC.⟦ f s , j ⟧ k)
    power s j zero = IsCommRingHom.pres1 (h .snd)
    power s j (suc k) = IsCommRingHom.pres· (h .snd) _ _ ∙ cong (M.Slots.ξ (F.Fin m) (f s) (suc j) B.R.·_) (power s j k)
  row : ∀ s (v : ℕ → ℕ) (xs : L.List ℕ) → h .fst (A.Mv.monomial-value (A.P.make (λ j → s , v j) xs))
    ≡ B.Mv.monomial-value (B.P.make (λ j → f s , v j) xs)
  row s v L.[] = IsCommRingHom.pres1 (h .snd)
  row s v (r L.∷ rs) = IsCommRingHom.pres· (h .snd) _ _ ∙ cong₂ B.R._·_ (power s (v 0) r) (row s (λ j → v (suc j)) rs)
  product : (k : ℕ) (a : F.Fin k → A.P.M.Monomial) (b : F.Fin k → B.P.M.Monomial) →
    ((i : F.Fin k) → h .fst (A.Mv.monomial-value (a i)) ≡ B.Mv.monomial-value (b i)) →
    h .fst (A.Mv.monomial-value (A.P.P.productFin k a)) ≡ B.Mv.monomial-value (B.P.P.productFin k b)
  product zero a b agreement = IsCommRingHom.pres1 (h .snd)
  product (suc k) a b agreement = IsCommRingHom.pres· (h .snd) _ _ ∙ cong₂ B.R._·_ (agreement F.zero)
    (product k (λ i → a (F.suc i)) (λ i → b (F.suc i)) (λ i → agreement (F.suc i)))

module More (n : ℕ) (rows : At.P.DigitsBySlot (suc n)) where
  module T = At (suc n)
  module H = At 1
  module Tail = At n
  module Left = Rename 1 (suc n) (Cat.left 1 n)
  module R = Rename n (suc n) F.suc
  head : H.P.DigitsBySlot
  head _ = rows F.zero
  tail : Tail.P.DigitsBySlot
  tail i = rows (F.suc i)
  split : Cat.concatenate 1 n (H.polynomial head) (Tail.polynomial tail) ≡ T.polynomial rows
  split = cong₂ T.R._·_ (cong (Left.h .fst) (H.R.·IdR _) ∙ Left.row F.zero (λ j → j) (head F.zero .fst))
    (R.product n _ _ λ i → R.row i (λ j → j) (tail i .fst))
