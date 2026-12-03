{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Algebra.MilnorBigradedMultiplication where

-- Ordered concatenation adds the exact internal degrees in the actual
-- normalized Milnor complex. Its differential and boundary formulas
-- are the previously proved formulas on the underlying polynomials.

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat.Base using (ℕ; zero; suc) renaming (_+_ to _+ℕ_)
import Cubical.Data.Nat.Properties as Nat
import Cubical.Data.FinData.Base as Fin
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Algebra.Group.Subgroup using (kerGroup≡)
import HopfInvariantOne.Algebra.MilnorPolynomial as Milnor
import HopfInvariantOne.Algebra.MilnorConcatenation as Concat
import HopfInvariantOne.Algebra.MilnorNormalized as Normalized
import HopfInvariantOne.Algebra.MilnorNormalizedMultiplication as NM
import HopfInvariantOne.Algebra.MilnorInternalGrading as Internal
import HopfInvariantOne.Algebra.PolynomialGrading as Grading
import HopfInvariantOne.Algebra.MilnorBigraded as B

module Renaming (n m : ℕ) (ren : Fin.Fin n → Fin.Fin m) where
  module S = Internal.At n
  module T = Internal.At m
  module Criterion = Grading.Map S.Variable T.Variable S.cost T.cost (Milnor.renameSlots ren)

  generator-condition : Criterion.GeneratorCondition
  generator-condition (s , j) = T.G.generator (ren s , j) .snd

  module Restricted = Criterion.FromGenerators generator-condition
  open Restricted public using (hom; underlying)

homogeneous-product : (degree degree' n m : ℕ)
  → Internal.Homogeneous degree n .fst → Internal.Homogeneous degree' m .fst
  → Internal.Homogeneous (degree +ℕ degree') (n +ℕ m) .fst
homogeneous-product degree degree' n m a b = Internal.At.G.product (n +ℕ m) degree degree'
  (Renaming.hom n (n +ℕ m) (Concat.left n m) degree .fst a)
  (Renaming.hom m (n +ℕ m) (Concat.right n m) degree' .fst b)

product : (degree degree' n m : ℕ) → B.N degree n .fst → B.N degree' m .fst
  → B.N (degree +ℕ degree') (n +ℕ m) .fst
product degree degree' n m a b = NM.product n m (a .fst) (b .fst) ,
  homogeneous-product degree degree' n m
    (B.asHomogeneous degree n .fst a) (B.asHomogeneous degree' m .fst b) .snd

product-underlying : (degree degree' n m : ℕ) (a : B.N degree n .fst) (b : B.N degree' m .fst)
  → product degree degree' n m a b .fst ≡ NM.product n m (a .fst) (b .fst)
product-underlying degree degree' n m a b = refl

leftLinear : (degree degree' n m : ℕ) (b : B.N degree' m .fst)
  → AbGroupHom (B.N degree n) (B.N (degree +ℕ degree') (n +ℕ m))
leftLinear degree degree' n m b .fst a = product degree degree' n m a b
leftLinear degree degree' n m b .snd = makeIsGroupHom λ a a' →
  kerGroup≡ (B.discard (degree +ℕ degree') (n +ℕ m))
    (IsGroupHom.pres· (NM.leftLinear n m (b .fst) .snd) (a .fst) (a' .fst))

rightLinear : (degree degree' n m : ℕ) (a : B.N degree n .fst)
  → AbGroupHom (B.N degree' m) (B.N (degree +ℕ degree') (n +ℕ m))
rightLinear degree degree' n m a .fst b = product degree degree' n m a b
rightLinear degree degree' n m a .snd = makeIsGroupHom λ b b' →
  kerGroup≡ (B.discard (degree +ℕ degree') (n +ℕ m))
    (IsGroupHom.pres· (NM.rightLinear n m (a .fst) .snd) (b .fst) (b' .fst))

product-closed : (degree degree' n m : ℕ) (a : B.N degree n .fst) (b : B.N degree' m .fst)
  → B.d degree n .fst a ≡ AbGroupStr.0g (B.N degree (suc n) .snd)
  → B.d degree' m .fst b ≡ AbGroupStr.0g (B.N degree' (suc m) .snd)
  → B.d (degree +ℕ degree') (n +ℕ m) .fst (product degree degree' n m a b)
    ≡ AbGroupStr.0g (B.N (degree +ℕ degree') (suc (n +ℕ m)) .snd)
product-closed degree degree' n m a b da db =
  kerGroup≡ (B.discard (degree +ℕ degree') (suc (n +ℕ m)))
    (NM.product-closed n m (a .fst) (b .fst) (cong fst da) (cong fst db))

transport-include : (degree : ℕ) {n m : ℕ} (p : n ≡ m) (x : B.N degree n .fst)
  → (subst (λ k → B.N degree k .fst) p x) .fst ≡ subst (λ k → Normalized.N k .fst) p (x .fst)
transport-include degree {n} p = J
  (λ m p → (x : B.N degree n .fst) → (subst (λ k → B.N degree k .fst) p x) .fst
    ≡ subst (λ k → Normalized.N k .fst) p (x .fst))
  (λ x → cong fst (substRefl {B = λ k → B.N degree k .fst} x)
    ∙ sym (substRefl {B = λ k → Normalized.N k .fst} (x .fst))) p

productRightSuc : (degree degree' n m : ℕ) → B.N degree n .fst → B.N degree' (suc m) .fst
  → B.N (degree +ℕ degree') (suc (n +ℕ m)) .fst
productRightSuc degree degree' n m a b = subst (λ k → B.N (degree +ℕ degree') k .fst)
  (Nat.+-suc n m) (product degree degree' n (suc m) a b)

productRightSuc-underlying : (degree degree' n m : ℕ)
  (a : B.N degree n .fst) (b : B.N degree' (suc m) .fst)
  → productRightSuc degree degree' n m a b .fst ≡ NM.productRightSuc n m (a .fst) (b .fst)
productRightSuc-underlying degree degree' n m a b = transport-include (degree +ℕ degree')
  (Nat.+-suc n m) (product degree degree' n (suc m) a b)

with-right-cocycle : (degree degree' n m : ℕ) (a : B.N degree n .fst) (b : B.N degree' m .fst)
  → B.d degree' m .fst b ≡ AbGroupStr.0g (B.N degree' (suc m) .snd)
  → B.d (degree +ℕ degree') (n +ℕ m) .fst (product degree degree' n m a b)
    ≡ product degree degree' (suc n) m (B.d degree n .fst a) b
with-right-cocycle degree degree' n m a b db =
  kerGroup≡ (B.discard (degree +ℕ degree') (suc (n +ℕ m)))
    (NM.with-right-cocycle n m (a .fst) (b .fst) (cong fst db))

with-left-cocycle : (degree degree' n m : ℕ) (a : B.N degree n .fst) (b : B.N degree' m .fst)
  → B.d degree n .fst a ≡ AbGroupStr.0g (B.N degree (suc n) .snd)
  → B.d (degree +ℕ degree') (n +ℕ m) .fst (product degree degree' n m a b)
    ≡ productRightSuc degree degree' n m a (B.d degree' m .fst b)
with-left-cocycle degree degree' n m a b da =
  kerGroup≡ (B.discard (degree +ℕ degree') (suc (n +ℕ m)))
    (NM.with-left-cocycle n m (a .fst) (b .fst) (cong fst da)
     ∙ sym (productRightSuc-underlying degree degree' n m a (B.d degree' m .fst b)))

Leibniz : (degree degree' n m : ℕ) (a : B.N degree n .fst) (b : B.N degree' m .fst)
  → B.d (degree +ℕ degree') (n +ℕ m) .fst (product degree degree' n m a b)
    ≡ AbGroupStr._+_ (B.N (degree +ℕ degree') (suc (n +ℕ m)) .snd)
      (product degree degree' (suc n) m (B.d degree n .fst a) b)
      (productRightSuc degree degree' n m a (B.d degree' m .fst b))
Leibniz degree degree' n m a b =
  kerGroup≡ (B.discard (degree +ℕ degree') (suc (n +ℕ m)))
    (NM.normalized-Leibniz n m (a .fst) (b .fst)
     ∙ cong (AbGroupStr._+_ (Normalized.N (suc (n +ℕ m)) .snd)
         (NM.product (suc n) m (Normalized.d n .fst (a .fst)) (b .fst)))
       (sym (productRightSuc-underlying degree degree' n m a (B.d degree' m .fst b))))
