{-# OPTIONS --safe --cubical #-}
module HopfInvariantOne.Algebra.MilnorWordSubstitution where

-- Empty words encode the counit, and nonempty ordered words encode
-- iterated coproducts. Substitution of words is realized by actual
-- polynomial homomorphisms; no quotient by tensor order is taken.

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat.Base using (ℕ; zero; suc)
open import Cubical.Data.List.Base using (List; []; _∷_; _++_)
import Cubical.Data.List.Properties as List
open import Cubical.Data.Sigma.Base using (_×_)
open import Cubical.Algebra.CommRing
open import Cubical.Algebra.CommRing.Instances.Bool using (BoolCR)
import Cubical.Algebra.CommRing.Polynomials.Typevariate.Base as P
import HopfInvariantOne.Algebra.CubicPolynomial as CP
import HopfInvariantOne.Algebra.MilnorPolynomial as M
import HopfInvariantOne.Algebra.MilnorConvolution as CV
import HopfInvariantOne.Algebra.MilnorCoassociativity as CA

substituteWord : {S T : Type₀} → (S → List T) → List S → List T
substituteWord f [] = []
substituteWord f (s ∷ w) = f s ++ substituteWord f w

mapWord : {S T : Type₀} → (S → T) → List S → List T
mapWord f [] = []
mapWord f (s ∷ w) = f s ∷ mapWord f w

substitute-single : {S T : Type₀} (f : S → List T) (s : S)
  → substituteWord f (s ∷ []) ≡ f s
substitute-single f s = List.++-unit-r (f s)

substitute-singletons : {S T : Type₀} (f : S → T) (w : List S)
  → substituteWord (λ s → f s ∷ []) w ≡ mapWord f w
substitute-singletons f [] = refl
substitute-singletons f (s ∷ w) = cong (f s ∷_) (substitute-singletons f w)

map-append : {S T : Type₀} (f : S → T) (v w : List S)
  → mapWord f (v ++ w) ≡ mapWord f v ++ mapWord f w
map-append f [] w = refl
map-append f (s ∷ v) w = cong (f s ∷_) (map-append f v w)

substitute-after-map : {S T U : Type₀} (f : S → T) (g : T → List U) (w : List S)
  → substituteWord g (mapWord f w) ≡ substituteWord (λ s → g (f s)) w
substitute-after-map f g [] = refl
substitute-after-map f g (s ∷ w) = cong (g (f s) ++_) (substitute-after-map f g w)

map-after-substitute : {S T U : Type₀} (f : T → U) (g : S → List T) (w : List S)
  → mapWord f (substituteWord g w) ≡ substituteWord (λ s → mapWord f (g s)) w
map-after-substitute f g [] = refl
map-after-substitute f g (s ∷ w) = map-append f (g s) (substituteWord g w)
  ∙ cong (mapWord f (g s) ++_) (map-after-substitute f g w)

substitute-cong : {S T : Type₀} (f g : S → List T)
  → ((s : S) → f s ≡ g s) → (w : List S)
  → substituteWord f w ≡ substituteWord g w
substitute-cong f g pointwise [] = refl
substitute-cong f g pointwise (s ∷ w) =
  cong₂ _++_ (pointwise s) (substitute-cong f g pointwise w)

module Evaluation {ℓ} {S : Type₀} (R : CommRing ℓ)
  (two-zero : let open CommRingStr (R .snd) in 1r + 1r ≡ 0r)
  (values : S → ℕ → R .fst)
  (unit-value : (s : S) → values s zero ≡ CommRingStr.1r (R .snd)) where
  open CommRingStr (R .snd)
  module C = CV.Construction R two-zero
  module Cong = CA.ConvolutionCongruence R two-zero

  wordValue : List S → ℕ → R .fst
  wordValue [] = C.unitSequence
  wordValue (s ∷ w) = C.convolution (values s) (wordValue w)

  word-zero : (w : List S) → wordValue w zero ≡ 1r
  word-zero [] = refl
  word-zero (s ∷ w) = cong₂ _·_ (unit-value s) (word-zero w) ∙ ·IdR 1r

  single-value : (s : S) (n : ℕ) → wordValue (s ∷ []) n ≡ values s n
  single-value s = C.convolution-unit-right (values s)

  append-value : (v w : List S) (n : ℕ)
    → wordValue (v ++ w) n ≡ C.convolution (wordValue v) (wordValue w) n
  append-value [] w n = sym (C.convolution-unit-left (wordValue w) n)
  append-value (s ∷ v) w n = Cong.convolution-cong
    (values s) (wordValue (v ++ w)) (values s) (C.convolution (wordValue v) (wordValue w))
    (λ _ → refl) (append-value v w) n
    ∙ sym (C.convolution-associative (values s) (wordValue v) (wordValue w) n)

module InSlots (S : Type₀) where
  module Slots = M.Slots S
  module E = Evaluation (M.TensorRing S) (CP.two-zero (S × ℕ)) Slots.ξ (λ _ → refl)
  open E public

module Substitution {S T : Type₀} (words : S → List T) where
  module Source = InSlots S
  module Target = InSlots T
  module E = M.SlotEvaluation (M.TensorRing T) (P.constPolynomial BoolCR (T × ℕ))
    S (λ s → Target.wordValue (words s)) (λ s → Target.word-zero (words s))

  hom : CommRingHom (M.TensorRing S) (M.TensorRing T)
  hom = E.hom

  ξ-image : (s : S) (n : ℕ)
    → hom .fst (Source.Slots.ξ s n) ≡ Target.wordValue (words s) n
  ξ-image = E.ξ-image

  private
    module Natural = CV.Morphism (M.TensorRing S) (M.TensorRing T)
      (CP.two-zero (S × ℕ)) (CP.two-zero (T × ℕ)) hom

  unit-image : (n : ℕ) → hom .fst (Source.C.unitSequence n) ≡ Target.C.unitSequence n
  unit-image zero = IsCommRingHom.pres1 (hom .snd)
  unit-image (suc n) = IsCommRingHom.pres0 (hom .snd)

  word-image : (w : List S) (n : ℕ)
    → hom .fst (Source.wordValue w n) ≡ Target.wordValue (substituteWord words w) n
  word-image [] n = unit-image n
  word-image (s ∷ w) n =
    Natural.convolution-image (Source.Slots.ξ s) (Source.wordValue w) n
    ∙ Target.Cong.convolution-cong
        (λ i → hom .fst (Source.Slots.ξ s i))
        (λ j → hom .fst (Source.wordValue w j))
        (Target.wordValue (words s)) (Target.wordValue (substituteWord words w))
        (ξ-image s) (word-image w) n
    ∙ sym (Target.append-value (words s) (substituteWord words w) n)

module Composition {S T U : Type₀} (first : S → List T) (second : T → List U) where
  module First = Substitution first
  module Second = Substitution second
  module Composite = Substitution (λ s → substituteWord second (first s))

  composition : (p : M.TensorRing S .fst)
    → Second.hom .fst (First.hom .fst p) ≡ Composite.hom .fst p
  composition = CP.hom-agreement (Second.hom ∘cr First.hom) Composite.hom
    (λ _ → refl)
    (λ { (s , n) → Second.word-image (first s) (suc n) })

word-substitution-cong : {S T : Type₀} (f g : S → List T)
  → ((s : S) → f s ≡ g s) → (p : M.TensorRing S .fst)
  → Substitution.hom f .fst p ≡ Substitution.hom g .fst p
word-substitution-cong f g pointwise = CP.hom-agreement (Substitution.hom f) (Substitution.hom g)
  (λ _ → refl) (λ { (s , n) → cong (λ w → InSlots.wordValue _ w (suc n)) (pointwise s) })

identity : (S : Type₀) (p : M.TensorRing S .fst)
  → Substitution.hom (λ s → s ∷ []) .fst p ≡ p
identity S = CP.hom-agreement (Substitution.hom (λ s → s ∷ [])) (idCommRingHom (M.TensorRing S))
  (λ _ → refl) (λ { (s , n) → InSlots.single-value S s (suc n) })
