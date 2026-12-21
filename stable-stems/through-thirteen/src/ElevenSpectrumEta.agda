{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ElevenSpectrumEta where

-- The two ways of multiplying an arbitrary degree-nine class by η².
-- The result on μ is independent of every bracket choice. Together
-- with β₁η = 0 this also computes η on the marked degree-ten generator.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed using (_∘∙_; ∘∙-assoc)
open import Cubical.Foundations.Equiv using (_≃_; invEq; secEq; retEq)
open import Cubical.Data.Nat.Base using (ℕ; _+_)
open import Cubical.Data.Unit using (tt)
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.HITs.SetTruncation as ST using (∣_∣₂)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms using (GroupEquiv; IsGroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (invGroupEquiv)
open import StableStems.Range using (module Stem)
open import SpectrumPairings using (module Pair; read; read-class)
open import SpectrumCharts using (G; from-base; first-at-one; second; second-at-one)
open SpectrumCharts.Products using (image; zero-class)
open import ThreeByThree using (send)
open import SuspensionComposition using (raise)
open import HopfLiftDesuspension using (suspend-composite-at)
open import MuClassification using (Candidate; exists)
import LowProducts as P
import MuProduct as M
import NineClassification
import TenthComplete as Ten
import TenthSpectrumEta
import TenthSpectrumBeta
import ElevenOrderEight
open IsGroupHom using (pres1; pres·)

private
  module J = GroupStr (snd M.Eleven)
  abstract
    -- Compare the two iterated suspensions in short chains to keep
    -- conversion independent of the normal forms of high sphere maps.
    left₆ : P.ηη.left 6 ≡ P.η 7
    left₆ = refl
    left₁₂ : P.ηη.left 12 ≡ P.η 13
    left₁₂ = cong (raise 10 9 6) left₆
    left₁₈ : P.ηη.left 18 ≡ P.η 19
    left₁₈ = cong (raise 16 15 6) left₁₂
    right₆ : P.ηη.right 6 ≡ P.η 8
    right₆ = refl
    right₁₂ : P.ηη.right 12 ≡ P.η 14
    right₁₂ = cong (raise 11 10 6) right₆
    right₁₈ : P.ηη.right 18 ≡ P.η 20
    right₁₈ = cong (raise 17 16 6) right₁₂

    square : ∣ Stem.suspend 2 (P.η² 0) 18 ∣₂ ≡ ∣ P.η 19 ∘∙ P.η 20 ∣₂
    square = sym (P.η·η 18) ∙ cong ∣_∣₂ (cong₂ _∘∙_ left₁₈ right₁₈)

    beta-zero : fst M.again Ten.β₁ ≡ J.1g
    beta-zero = sym (J.·IdR z) ∙ cong (z J.·_) (sym (M.Right.twice (S₊∙ 13) 20 (fst (fst (Stem.step 10 0)) Ten.β₁)))
      ∙ send {n = 3} M.again Ten.β₁ Ten.three
      where
      z : fst M.Eleven
      z = fst M.again Ten.β₁

module At (k : ℕ) where
  module Nine = TenthSpectrumEta.At (1 + k)
  module Beta = TenthSpectrumBeta.At (1 + k)
  module Eta = Pair 21 22 (S₊∙ 13) (read 10 (1 + k) 1) (read 1 (10 + k) 19)
    (from-base 11 k)
  module Square = Pair 20 22 (S₊∙ 13) (read 9 (2 + k) 2) (read 2 (9 + k) 17)
    (from-base 11 k)
  module Double = Pair 3 4 (S₊∙ 4) (read 1 (10 + k) 1) (read 1 (10 + k) 1)
    (from-base 2 (9 + k))
  open Nine public using (η; μ)
  open Beta public using (β₁)

  η² : fst (G 2 (9 + k))
  η² = fst (fst (second (9 + k))) (1 , tt)

  μη : fst (G 10 (1 + k))
  μη = image 10 (1 + k) Ten.μη

  μη² : fst (G 11 k)
  μη² = image 11 k M.μη²

  private
    module A = GroupStr (snd (G 11 k))
    module B = GroupStr (snd (G 10 (1 + k)))

    abstract
      read-η : (d : ℕ) → fst (fst (read 1 (10 + k) d)) η ≡ ∣ P.η d ∣₂
      read-η d = cong (fst (fst (read 1 (10 + k) d))) (first-at-one (10 + k))
        ∙ read-class 1 (10 + k) d (P.η 0)

  abstract
    η·η : Double.product η η ≡ η²
    η·η = Double.evaluate η η (P.η 1) (P.η 1) (read-η 1) (read-η 1)
      ∙ sym (second-at-one (9 + k))

    action : (x : fst M.Ten) → Eta.product (image 10 (1 + k) x) η ≡ image 11 k (fst M.again x)
    action = ST.elim (λ _ → isProp→isSet (A.is-set _ _)) λ f →
      Eta.evaluate (image 10 (1 + k) ∣ f ∣₂) η (Stem.suspend 10 f 1) (P.η 19)
        (read-class 10 (1 + k) 1 f) (read-η 19)

    action² : (x : fst M.Nine) → Square.product (image 9 (2 + k) x) η² ≡
      image 11 k (fst M.by-η² x)
    action² = ST.elim (λ _ → isProp→isSet (A.is-set _ _)) λ f →
      Square.evaluate (image 9 (2 + k) ∣ f ∣₂) η² (Stem.suspend 9 f 2) (Stem.suspend 2 (P.η² 0) 17)
        (read-class 9 (2 + k) 2 f)
        (cong (fst (fst (read 2 (9 + k) 17))) (second-at-one (9 + k))
          ∙ read-class 2 (9 + k) 17 (P.η² 0))
      ∙ cong (image 11 k) (cong (ST.map (Stem.suspend 9 f 2 ∘∙_)) square
        ∙ cong ∣_∣₂ (sym (∘∙-assoc (Stem.suspend 9 f 2) (P.η 19) (P.η 20))
        ∙ cong (_∘∙ P.η 20) (sym (suspend-composite-at 20 21 (Stem.suspend 9 f 1) (P.η 18)))))

    associative : (x : fst (G 9 (2 + k))) →
      Eta.product (Nine.product x η) η ≡ Square.product x (Double.product η η)
    associative x = subst (λ y → Eta.product (Nine.product y η) η ≡ Square.product y (Double.product η η))
      (secEq e x) (cong (λ y → Eta.product y η) (Nine.action a) ∙ action (fst M.right a)
        ∙ sym (action² a) ∙ cong (Square.product (image 9 (2 + k) a)) (sym η·η))
      where
      e : fst M.Nine ≃ fst (G 9 (2 + k))
      e = fst (from-base 9 (2 + k))
      a : fst M.Nine
      a = invEq e x

    β₁·η : Eta.product β₁ η ≡ A.1g
    β₁·η = action Ten.β₁ ∙ cong (image 11 k) beta-zero ∙ pres1 (snd (from-base 11 k))

    μ·η² : (c : Candidate) → Square.product (μ c) η² ≡ μη²
    μ·η² c = action² (NineClassification.μ c) ∙ cong (image 11 k) (sym (M.μη²-computes c))

    μη·η : Eta.product μη η ≡ μη²
    μη·η = T.rec (A.is-set _ _) (λ c → cong (λ y → Eta.product y η) (sym (Nine.μ·η c))
      ∙ associative (μ c) ∙ cong (Square.product (μ c)) η·η ∙ μ·η² c) exists

    generator : Eta.product (μη B.· β₁) η ≡ μη²
    generator = pres· (snd (Eta.by-right η)) μη β₁ ∙ cong₂ A._·_ μη·η β₁·η ∙ A.·IdR _

    nonzero : ¬ (μη² ≡ A.1g)
    nonzero p = ElevenOrderEight.nonzero (sym (retEq (fst e) M.μη²)
      ∙ cong (invEq (fst e)) p ∙ pres1 (snd (invGroupEquiv e)))
      where
      e : GroupEquiv M.Eleven (G 11 k)
      e = from-base 11 k
