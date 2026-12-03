{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Algebra.AdmissibleSimpleSystem where

-- The homogeneous algebraic model has an actual F₂ basis consisting of
-- products of distinct Frobenius factors, labelled by literal admissible
-- words of excess ≤ n. On a basis vector the equivalence is the actual
-- monomial value of the displayed product in the polynomial HIT.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Equiv
open import Cubical.Data.Nat
open import Cubical.Data.Nat.Order
open import Cubical.Data.Bool using (true; false; isSetBool)
open import Cubical.Data.Sigma
open import Cubical.Data.Unit using (tt)
import Cubical.Data.FinData.Base as F
import Cubical.Data.FinData.Properties as FP
import Cubical.HITs.FreeComMonoids.Base as FCM
open import Cubical.Algebra.CommRing using (CommRing→AbGroup)
open import Cubical.Algebra.CommRing.Instances.Bool using (BoolCR)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.MorphismProperties
import HopfInvariantOne.Algebra.AdmissibleWords as Words
import HopfInvariantOne.Algebra.AdmissibleBinaryMonomials as Binary
import HopfInvariantOne.Algebra.BinarySubset as Bits
open import HopfInvariantOne.Algebra.CubicFrobenius using (twoPower)
import HopfInvariantOne.Algebra.PolynomialGrading as Grade
import HopfInvariantOne.Algebra.PolynomialSubsetBasis as Selected
import HopfInvariantOne.Algebra.DirectSumEquivalences as Reindexing
import HopfInvariantOne.Algebra.DirectSumSelection as Sum

twoPower-standard : ∀ n → twoPower n ≡ 2 ^ n
twoPower-standard zero = refl
twoPower-standard (suc n) = cong₂ _+_ (twoPower-standard n) (twoPower-standard n)
  ∙ cong (2 ^ n +_) (sym (+-zero (2 ^ n)))

module At (n D : ℕ) (positive : 0 < n) where
  module B = Binary.At n D positive
  module C = B.C
  module W = Words.At n positive using (encode; word-equivalence; encoded-degree)
  Position = F.Fin C.size × F.Fin D
  word : Position → Words.Limited n
  word (i , j) = W.encode (C.label i , F.toℕ j)
  word-injective : ∀ a b → word a ≡ word b → a ≡ b
  word-injective (i , j) (k , l) p = ΣPathP (C.injective i k (cong fst both) , FP.inj-toℕ (cong snd both))
    where both = sym (retEq W.word-equivalence (C.label i , F.toℕ j))
                ∙ cong (invEq W.word-equivalence) p ∙ retEq W.word-equivalence (C.label k , F.toℕ l)
  word-weight : ∀ i j → n + Words.degree (word (i , j) .fst) ≡ twoPower (F.toℕ j) · C.cost (C.label i)
  word-weight i j = W.encoded-degree (C.label i) (F.toℕ j) ∙ cong (_· C.cost (C.label i)) (sym (twoPower-standard (F.toℕ j)))

  module P = Grade.Construction (Words.Strict n) C.cost
  module S = Selected.Construction (Words.Strict n) (P.in-degree D)
  module V = Sum.Construction B.Squarefree (λ _ → CommRing→AbGroup BoolCR)
  actual-index : Iso B.Monomials S.D.Index
  Iso.fun actual-index (m , p) = m , P.in-degree-complete D m p
  Iso.inv actual-index (m , selected) = m , P.in-degree-sound D m selected
  Iso.sec actual-index _ = Σ≡Prop (λ _ → isSetBool _ _) refl
  Iso.ret actual-index _ = Σ≡Prop (λ _ → isSetℕ _ _) refl
  indices = compEquiv B.binary-index (isoToEquiv actual-index)
  private module R = Reindexing.Reindex B.Squarefree S.D.Index indices (CommRing→AbGroup BoolCR)
  squarefree-basis : AbGroupEquiv V.Total (P.Homogeneous D)
  squarefree-basis = compGroupEquiv R.equivalence S.equivalence

  factor : Words.Strict n → ℕ → B.M.Monomial
  factor v r = B.M.power FCM.⟦ v ⟧ (twoPower r)
  power-join : (m : B.M.Monomial) (a b : ℕ) → B.M.power m a FCM.· B.M.power m b ≡ B.M.power m (a + b)
  power-join m zero b = FCM.identityₗ (B.M.power m b)
  power-join m (suc a) b = sym (FCM.assoc m (B.M.power m a) (B.M.power m b)) ∙ cong (m FCM.·_) (power-join m a b)
  row : ∀ {b} → Words.Strict n → ℕ → Bits.Mask b → B.M.Monomial
  row {zero} v r tt = FCM.ε
  row {suc b} v r (false , rest) = row v (suc r) rest
  row {suc b} v r (true , rest) = factor v r FCM.· row v (suc r) rest
  row-powers : ∀ {b} v r (mask : Bits.Mask b) → row v r mask ≡ B.M.power FCM.⟦ v ⟧ (Bits.sumPowersFrom r mask)
  row-powers {zero} v r tt = refl
  row-powers {suc b} v r (false , rest) = row-powers v (suc r) rest
  row-powers {suc b} v r (true , rest) = cong (factor v r FCM.·_) (row-powers v (suc r) rest)
    ∙ power-join FCM.⟦ v ⟧ (twoPower r) (Bits.sumPowersFrom (suc r) rest)
  product-of-distinct : B.Rows → B.M.Monomial
  product-of-distinct rows = B.product C.size (λ i → row (C.label i) 0 (rows i))
  product-compute : ∀ rows → product-of-distinct rows ≡ B.encode rows
  product-compute rows = cong (B.product C.size) (funExt λ i →
    row-powers (C.label i) 0 (rows i) ∙ cong (B.M.power FCM.⟦ C.label i ⟧) (Bits.sumPowers-value (rows i)))
  on-basis : (a : B.Squarefree) → squarefree-basis .fst .fst (V.basis a .fst true) .fst
    ≡ S.P.monomial-value (product-of-distinct (a .fst))
  on-basis a = S.on-basis (indices .fst a) ∙ cong S.P.monomial-value (sym (product-compute (a .fst)))
