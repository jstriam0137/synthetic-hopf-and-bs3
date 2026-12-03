{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Algebra.MilnorWordTestSubstitution where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; zero; suc)
open import Cubical.Data.List.Base using (List; []; _∷_; _++_)
open import Cubical.Data.Bool using (Bool)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Algebra.CommRing
open import Cubical.Algebra.CommRing.Instances.Bool using (BoolCR)
import Cubical.Algebra.CommRing.Polynomials.Typevariate.UniversalProperty as UP
import HopfInvariantOne.Algebra.CubicPolynomial as CP
import HopfInvariantOne.Algebra.MilnorPolynomial as M
import HopfInvariantOne.Algebra.MilnorConvolution as Conv
import HopfInvariantOne.Algebra.MilnorWordSubstitution as W

-- Polynomial extensionality for evaluations in an arbitrary target.
module Agreement {V : Type₀} {R : CommRing ℓ-zero}
  (f g : CommRingHom (CP.PolynomialRing V) R)
  (constants : (b : Bool) → f .fst (CP.Polynomial.const b) ≡ g .fst (CP.Polynomial.const b))
  (variables : (v : V) → f .fst (CP.Polynomial.var v) ≡ g .fst (CP.Polynomial.var v)) where
  private module S = CommRingStr (R .snd)
  agrees : ∀ x → f .fst x ≡ g .fst x
  agrees = UP.elimProp (S.is-set _ _) (variables _) (constants _)
    (λ {x} {y} p q → IsCommRingHom.pres+ (f .snd) x y ∙ cong₂ S._+_ p q ∙ sym (IsCommRingHom.pres+ (g .snd) x y))
    (λ {x} {y} p q → IsCommRingHom.pres· (f .snd) x y ∙ cong₂ S._·_ p q ∙ sym (IsCommRingHom.pres· (g .snd) x y))

module At (R : CommRing ℓ-zero) (two-zero : let open CommRingStr (R .snd) in 1r + 1r ≡ 0r)
  (constants : CommRingHom BoolCR R) (S : Type₀) (values : S → ℕ → R .fst)
  (unit : (s : S) → values s zero ≡ CommRingStr.1r (R .snd)) where
  module E = W.Evaluation R two-zero values unit
  module Test {T : Type₀} (blocks : T → List S) = M.SlotEvaluation R constants T
    (λ t → E.wordValue (blocks t)) (λ t → E.word-zero (blocks t))

  module From {T : Type₀} (blocks : T → List S) where
    module O = Test blocks
    module C = W.InSlots T
    private module N = Conv.Morphism (M.TensorRing T) R (CP.two-zero (T × ℕ)) two-zero O.hom

    abstract
      word : (w : List T) (k : ℕ) → O.hom .fst (C.wordValue w k) ≡ E.wordValue (W.substituteWord blocks w) k
      word [] zero = IsCommRingHom.pres1 (O.hom .snd)
      word [] (suc k) = IsCommRingHom.pres0 (O.hom .snd)
      word (t ∷ w) k = N.convolution-image (M.Slots.ξ T t) (C.wordValue w) k
        ∙ E.Cong.convolution-cong _ _ _ _ (O.ξ-image t) (word w) k
        ∙ sym (E.append-value (blocks t) (W.substituteWord blocks w) k)

    module Substitute {U : Type₀} (ws : U → List T) (bs : U → List S)
      (entries : (u : U) → W.substituteWord blocks (ws u) ≡ bs u) where
      module I = Test bs
      module D = W.Substitution ws
      abstract
        formula : (x : M.TensorRing U .fst) → O.hom .fst (D.hom .fst x) ≡ I.hom .fst x
        formula = Agreement.agrees (O.hom ∘cr D.hom) I.hom (λ _ → refl) (λ { (u , k) →
          cong (O.hom .fst) (D.ξ-image u (suc k)) ∙ word (ws u) (suc k)
          ∙ cong (λ b → E.wordValue b (suc k)) (entries u) ∙ sym (I.ξ-image u (suc k)) })

    module Rename {U : Type₀} (f : U → T) where
      module I = Test (λ u → blocks (f u))
      abstract
        formula : (x : M.TensorRing U .fst) → O.hom .fst (M.renameSlots f .fst x) ≡ I.hom .fst x
        formula = Agreement.agrees (O.hom ∘cr M.renameSlots f) I.hom (λ _ → refl) (λ _ → refl)
