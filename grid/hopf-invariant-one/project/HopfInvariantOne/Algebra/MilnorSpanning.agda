{-# OPTIONS --safe --cubical #-}
module HopfInvariantOne.Algebra.MilnorSpanning where

-- Every element of the genuine countable three-slot polynomial HIT is
-- merely a finite F₂ sum of explicit Milnor tensor monomials. The proof
-- uses its universal propositional eliminator, including the negative
-- and higher-constructor cases supplied by that checked eliminator.

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat.Base using (ℕ; zero; suc)
open import Cubical.Data.Bool.Base
open import Cubical.Data.Sigma.Base using (_×_)
open import Cubical.Data.List.Base using (List; []; _∷_; _++_; map)
import Cubical.Data.FinData as F
open import Cubical.Algebra.CommRing
open import Cubical.Algebra.Ring.Properties
open import Cubical.Algebra.CommRing.Instances.Bool using (BoolCR)
import Cubical.Algebra.CommRing.Polynomials.Typevariate.UniversalProperty as U
open import Cubical.Tactics.CommRingSolver
import Cubical.HITs.PropositionalTruncation as PT
import HopfInvariantOne.Algebra.MilnorProjection as MP
import HopfInvariantOne.Algebra.MilnorPolynomial as M
import HopfInvariantOne.Algebra.CubicPolynomial as CP

record TripleMonomial : Type where
  constructor tripleMonomial
  field
    first second third : MP.MilnorMonomial
open TripleMonomial public

unitMonomial : MP.MilnorMonomial
unitMonomial = MP.monomial 0 0 []

generatorMonomial : ℕ → MP.MilnorMonomial
generatorMonomial zero = MP.monomial 1 0 []
generatorMonomial (suc zero) = MP.monomial 0 1 []
generatorMonomial (suc (suc n)) = MP.monomial 0 0 (n ∷ [])

unitTriple : TripleMonomial
unitTriple = tripleMonomial unitMonomial unitMonomial unitMonomial

variableTriple : F.Fin 3 → ℕ → TripleMonomial
variableTriple F.zero n = tripleMonomial (generatorMonomial n) unitMonomial unitMonomial
variableTriple F.one n = tripleMonomial unitMonomial (generatorMonomial n) unitMonomial
variableTriple F.two n = tripleMonomial unitMonomial unitMonomial (generatorMonomial n)

multiplyTriple : TripleMonomial → TripleMonomial → TripleMonomial
multiplyTriple a b = tripleMonomial
  (MP.multiplyMonomial (first a) (first b))
  (MP.multiplyMonomial (second a) (second b))
  (MP.multiplyMonomial (third a) (third b))

-- Abstract ring parameters keep the algebraic proof independent of the
-- computational presentation of the later concrete polynomial ring.
module Evaluation {ℓ} (R : CommRing ℓ)
  (v₁ v₂ v₃ : ℕ → R .fst) where
  open CommRingStr (R .snd)
  module E = MP.InRing R

  value : TripleMonomial → R .fst
  value t = (E.evaluateMonomial v₁ (first t) · E.evaluateMonomial v₂ (second t))
    · E.evaluateMonomial v₃ (third t)

  unit-image : (v : ℕ → R .fst) → E.evaluateMonomial v unitMonomial ≡ 1r
  unit-image v = ·IdR (1r · 1r) ∙ ·IdL 1r

  generator-image : (v : ℕ → R .fst) (n : ℕ)
    → E.evaluateMonomial v (generatorMonomial n) ≡ v (suc n)
  generator-image v zero = ·IdR ((v 1 · 1r) · 1r)
    ∙ ·IdR (v 1 · 1r) ∙ ·IdR (v 1)
  generator-image v (suc zero) = ·IdR (1r · (v 2 · 1r))
    ∙ ·IdL (v 2 · 1r) ∙ ·IdR (v 2)
  generator-image v (suc (suc n)) =
    cong (_· (v (suc (suc (suc n))) · 1r)) (·IdL 1r)
    ∙ ·IdL (v (suc (suc (suc n))) · 1r)
    ∙ ·IdR (v (suc (suc (suc n))))

  unit-triple-image : value unitTriple ≡ 1r
  unit-triple-image =
    (λ i → (unit-image v₁ i · unit-image v₂ i) · unit-image v₃ i)
    ∙ ·IdR (1r · 1r) ∙ ·IdL 1r

  private
    rearrange : (a b c d e f : R .fst)
      → ((a · d) · (b · e)) · (c · f) ≡ ((a · b) · c) · ((d · e) · f)
    rearrange a b c d e f = solve! R

  multiplication : (a b : TripleMonomial)
    → value (multiplyTriple a b) ≡ value a · value b
  multiplication a b =
    (λ i →
      (E.evaluation-multiplicative v₁ (first a) (first b) i
       · E.evaluation-multiplicative v₂ (second a) (second b) i)
       · E.evaluation-multiplicative v₃ (third a) (third b) i)
    ∙ rearrange (E.evaluateMonomial v₁ (first a))
      (E.evaluateMonomial v₂ (second a)) (E.evaluateMonomial v₃ (third a))
      (E.evaluateMonomial v₁ (first b)) (E.evaluateMonomial v₂ (second b))
      (E.evaluateMonomial v₃ (third b))

open CommRingStr (M.C³ .snd)
open RingTheory (CommRing→Ring M.C³)
module E = Evaluation M.C³ (M.Three.ξ F.zero) (M.Three.ξ F.one) (M.Three.ξ F.two)

interpret : TripleMonomial → M.C³ .fst
interpret t = M.tensor₃ (first t) (second t) (third t)

interpret-variable : (s : F.Fin 3) (n : ℕ)
  → interpret (variableTriple s n) ≡ CP.Polynomial.var (s , n)
interpret-variable F.zero n =
  (λ i → (E.generator-image (M.Three.ξ F.zero) n i
          · E.unit-image (M.Three.ξ F.one) i)
          · E.unit-image (M.Three.ξ F.two) i)
  ∙ ·IdR (CP.Polynomial.var (F.zero , n) · 1r)
  ∙ ·IdR (CP.Polynomial.var (F.zero , n))
interpret-variable F.one n =
  (λ i → (E.unit-image (M.Three.ξ F.zero) i
          · E.generator-image (M.Three.ξ F.one) n i)
          · E.unit-image (M.Three.ξ F.two) i)
  ∙ ·IdR (1r · CP.Polynomial.var (F.one , n))
  ∙ ·IdL (CP.Polynomial.var (F.one , n))
interpret-variable F.two n =
  (λ i → (E.unit-image (M.Three.ξ F.zero) i
          · E.unit-image (M.Three.ξ F.one) i)
          · E.generator-image (M.Three.ξ F.two) n i)
  ∙ cong (_· CP.Polynomial.var (F.two , n)) (·IdL 1r)
  ∙ ·IdL (CP.Polynomial.var (F.two , n))

sumTensors : List TripleMonomial → M.C³ .fst
sumTensors [] = 0r
sumTensors (t ∷ ts) = interpret t + sumTensors ts

sum-append : (xs ys : List TripleMonomial)
  → sumTensors (xs ++ ys) ≡ sumTensors xs + sumTensors ys
sum-append [] ys = sym (+IdL (sumTensors ys))
sum-append (x ∷ xs) ys = cong (interpret x +_) (sum-append xs ys)
  ∙ +Assoc (interpret x) (sumTensors xs) (sumTensors ys)

sum-map-product : (x : TripleMonomial) (ys : List TripleMonomial)
  → sumTensors (map (multiplyTriple x) ys) ≡ interpret x · sumTensors ys
sum-map-product x [] = sym (0RightAnnihilates (interpret x))
sum-map-product x (y ∷ ys) =
  cong₂ _+_ (E.multiplication x y) (sum-map-product x ys)
  ∙ sym (·DistR+ (interpret x) (interpret y) (sumTensors ys))

products : List TripleMonomial → List TripleMonomial → List TripleMonomial
products [] ys = []
products (x ∷ xs) ys = map (multiplyTriple x) ys ++ products xs ys

sum-products : (xs ys : List TripleMonomial)
  → sumTensors (products xs ys) ≡ sumTensors xs · sumTensors ys
sum-products [] ys = sym (0LeftAnnihilates (sumTensors ys))
sum-products (x ∷ xs) ys = sum-append (map (multiplyTriple x) ys) (products xs ys)
  ∙ cong₂ _+_ (sum-map-product x ys) (sum-products xs ys)
  ∙ sym (·DistL+ (interpret x) (sumTensors xs) (sumTensors ys))

Spanned : M.C³ .fst → Type
Spanned p = PT.∥ Σ[ ts ∈ List TripleMonomial ] (p ≡ sumTensors ts) ∥₁

private
  variable-span : {v : F.Fin 3 × ℕ} → Spanned (CP.Polynomial.var v)
  variable-span {v = s , n} = PT.∣ (variableTriple s n ∷ []) ,
    (sym (interpret-variable s n) ∙ sym (+IdR (interpret (variableTriple s n)))) ∣₁

  constant-span : {r : Bool} → Spanned (CP.Polynomial.const r)
  constant-span {false} = PT.∣ [] , refl ∣₁
  constant-span {true} = PT.∣ (unitTriple ∷ []) ,
    sym (+IdR (interpret unitTriple) ∙ E.unit-triple-image) ∣₁

  sum-span : {x y : M.C³ .fst} → Spanned x → Spanned y → Spanned (x + y)
  sum-span = PT.rec2 PT.squash₁ (λ { (xs , px) (ys , py) →
    PT.∣ (xs ++ ys) , (cong₂ _+_ px py ∙ sym (sum-append xs ys)) ∣₁ })

  product-span : {x y : M.C³ .fst} → Spanned x → Spanned y → Spanned (x · y)
  product-span = PT.rec2 PT.squash₁ (λ { (xs , px) (ys , py) →
    PT.∣ products xs ys , (cong₂ _·_ px py ∙ sym (sum-products xs ys)) ∣₁ })

span : (p : M.C³ .fst) → Spanned p
span = U.elimProp (λ {x} → PT.squash₁) variable-span constant-span sum-span product-span
