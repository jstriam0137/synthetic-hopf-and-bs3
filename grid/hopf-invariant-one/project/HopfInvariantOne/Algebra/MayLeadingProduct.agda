{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Algebra.MayLeadingProduct where

-- Multiplicative leading terms in the genuine May filtered polynomial
-- ring. If two factors are known modulo one lower filtration step,
-- their product is known modulo one lower step of the sum weight.
-- The actual error element and its bound are constructed explicitly.

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat.Base using (ℕ; zero; suc; _+_)
import Cubical.Data.Nat.Properties as Nat
open import Cubical.Data.Nat.Order using (≤-reflexive)
open import Cubical.Data.List.Base using (List; []; _∷_)
open import Cubical.Algebra.CommRing
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Tactics.CommRingSolver using (solve!)
open import Cubical.Tactics.NatSolver using (solveℕ!)
import HopfInvariantOne.Algebra.MayFiltration as Filtration

module Expansion {ℓ} (R : CommRing ℓ) where
  module G = CommRingStr (R .snd)
  multiply : (x y r s : R .fst)
    → (x G.+ r) G.· (y G.+ s) ≡ (x G.· y) G.+ (((r G.· y) G.+ (x G.· s)) G.+ (r G.· s))
  multiply x y r s = solve! R

-- Keep the record's positivity check generic. Instantiating its fields
-- directly with the concrete selector-kernel groups makes Agda unfold
-- their entire monomial presentation during positivity analysis.
record LeadingData (Upper Lower Value : Type₀)
  (upperValue : Upper → Value) (lowerValue : Lower → Value)
  (add : Value → Value → Value) (x : Value) : Type₀ where
  field
    leading : Upper
    remainder : Lower
    expansion : x ≡ add (upperValue leading) (lowerValue remainder)

module At (arity : ℕ) where
  module F = Filtration.Construction arity
  module R = F.R

  Leading : ℕ → F.Ring .fst → Type₀
  Leading p x = LeadingData (F.Filtered (suc p) .fst) (F.Filtered p .fst) (F.Ring .fst)
    fst fst R._+_ x
  module Leading = LeadingData
  open Leading

  change-input : {p : ℕ} {x y : F.Ring .fst} → x ≡ y → Leading p y → Leading p x
  change-input path datum .leading = datum .leading
  change-input path datum .remainder = datum .remainder
  change-input path datum .expansion = path ∙ datum .expansion

  reweight : {p q : ℕ} {x : F.Ring .fst} → p ≡ q → Leading p x → Leading q x
  reweight {p} {q} path datum .leading = F.enlarge (suc p) (suc q) (≤-reflexive (cong suc path)) .fst (datum .leading)
  reweight {p} {q} path datum .remainder = F.enlarge p q (≤-reflexive path) .fst (datum .remainder)
  reweight path datum .expansion = datum .expansion

  module Product (p q : ℕ) (x y : F.Ring .fst) (a : Leading p x) (b : Leading q y) where
    budget = p + suc q
    module L = AbGroupStr (F.Filtered budget .snd)

    error-left : F.Filtered budget .fst
    error-left = F.product p (suc q) (a .remainder) (b .leading)

    error-right : F.Filtered budget .fst
    error-right = F.enlarge (suc p + q) budget (≤-reflexive (sym (Nat.+-suc p q))) .fst
      (F.product (suc p) q (a .leading) (b .remainder))

    error-both : F.Filtered budget .fst
    error-both = F.enlarge (p + q) budget (1 , solveℕ!) .fst
      (F.product p q (a .remainder) (b .remainder))

    datum : Leading budget (x R.· y)
    datum .leading = F.product (suc p) (suc q) (a .leading) (b .leading)
    datum .remainder = (error-left L.+ error-right) L.+ error-both
    datum .expansion = cong₂ R._·_ (a .expansion) (b .expansion)
      ∙ Expansion.multiply F.Ring (a .leading .fst) (b .leading .fst) (a .remainder .fst) (b .remainder .fst)

  multiply : {p q : ℕ} {x y : F.Ring .fst} → Leading p x → Leading q y → Leading (p + suc q) (x R.· y)
  multiply {p} {q} {x} {y} = Product.datum p q x y

  module Words (Atom : Type₀) (cost : Atom → ℕ) (value : Atom → F.Ring .fst)
    (generator : (a : Atom) → Leading (cost a) (value a)) where

    totalWeight : List Atom → ℕ
    totalWeight [] = zero
    totalWeight (a ∷ as) = suc (cost a) + totalWeight as

    imageWord : List Atom → F.Ring .fst
    imageWord [] = R.1r
    imageWord (a ∷ as) = value a R.· imageWord as

    primitiveWord : List Atom → F.Ring .fst
    primitiveWord [] = R.1r
    primitiveWord (a ∷ as) = generator a .leading .fst R.· primitiveWord as

    nonempty : (a : Atom) (as : List Atom) → Leading (cost a + totalWeight as) (imageWord (a ∷ as))
    nonempty a [] = reweight (sym (Nat.+-zero (cost a)))
      (change-input (R.·IdR (value a)) (generator a))
    nonempty a (b ∷ bs) = multiply (generator a) (nonempty b bs)

    primitive-image : (a : Atom) (as : List Atom)
      → nonempty a as .leading .fst ≡ primitiveWord (a ∷ as)
    primitive-image a [] = sym (R.·IdR (generator a .leading .fst))
    primitive-image a (b ∷ bs) = cong (R._·_ (generator a .leading .fst)) (primitive-image b bs)

    word-expansion : (a : Atom) (as : List Atom)
      → imageWord (a ∷ as) ≡ primitiveWord (a ∷ as) R.+ nonempty a as .remainder .fst
    word-expansion a as = nonempty a as .expansion
      ∙ cong (R._+ nonempty a as .remainder .fst) (primitive-image a as)
