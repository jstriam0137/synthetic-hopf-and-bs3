{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ProbeLowWords where

-- Four coefficient tests for the first two syzygies.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Bool using (Bool; false; true; true≢false)
open import Cubical.Data.List.Base using ([]; _∷_)
open import Cubical.Data.Unit using (tt)
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.HITs.SetTruncation using (∣_∣₂)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Cohomology.EilenbergMacLane.Base using (0ₕ∙)
open import HopfInvariantOne.Algebra.AdmissibleWords using (Word)
open import HopfInvariantOne.Geometry.SteenrodConnecting using (SqRed⁺; SqRed⁺Hom)
open import SuspendedProjectiveClass using (K)
open import SteenrodCoefficient using (module Window)
import SingleEMBasis
open IsGroupHom

open import AdamsTerms using (H; module At)
open import Cubical.Data.Sum.Base using (inl; inr)
import Cubical.HITs.PropositionalTruncation as T
open import BinarySubspace using (has; base; add; prop)
import BinaryLineKernel

u50 = ∣ idfun∙ (K 50) ∣₂
u51 = ∣ idfun∙ (K 51) ∣₂
u53 = ∣ idfun∙ (K 53) ∣₂
u55 = ∣ idfun∙ (K 55) ∣₂

abstract
  live₀ : ¬ ((SqRed⁺ 54 2 (SqRed⁺ 53 1 (SqRed⁺ 51 2 (SqRed⁺ 50 1 u50)))) ≡ 0ₕ∙ 56)
  live₀ z = true≢false (sym (E.compute 5 word tt) ∙ sym (E.project word refl)
    ∙ cong (fst (fst test)) (transportRefl (SqRed⁺ 54 2 (SqRed⁺ 53 1 (SqRed⁺ 51 2 (SqRed⁺ 50 1 u50)))) ∙ z)
    ∙ pres1 (snd (fst test)))
    where
    module A = Window 49 6
    word : Word
    word = 2 ∷ 1 ∷ 2 ∷ 1 ∷ []
    value : Word → Bool
    value (5 ∷ 1 ∷ []) = true
    value _ = false
    test : Σ[ χ ∈ A.Test ] A.Acts χ value
    test = A.extend (SingleEMBasis.Window.extend 49 6 (43 , refl)) value
    module E = A.Read (fst test) value (snd test)

abstract
  live₁ : ¬ ((SqRed⁺ 54 2 (SqRed⁺ 53 1 (SqRed⁺ 51 2 u51))) ≡ 0ₕ∙ 56)
  live₁ z = true≢false (sym (E.compute 5 word tt) ∙ sym (E.project word refl)
    ∙ cong (fst (fst test)) (transportRefl (SqRed⁺ 54 2 (SqRed⁺ 53 1 (SqRed⁺ 51 2 u51))) ∙ z)
    ∙ pres1 (snd (fst test)))
    where
    module A = Window 50 5
    word : Word
    word = 2 ∷ 1 ∷ 2 ∷ []
    value : Word → Bool
    value (5 ∷ []) = true
    value _ = false
    test : Σ[ χ ∈ A.Test ] A.Acts χ value
    test = A.extend (SingleEMBasis.Window.extend 50 5 (45 , refl)) value
    module E = A.Read (fst test) value (snd test)

abstract
  live₂ : ¬ ((SqRed⁺ 55 3 (SqRed⁺ 51 4 u51)) ≡ 0ₕ∙ 58)
  live₂ z = true≢false (sym (E.compute 5 word tt) ∙ sym (E.project word refl)
    ∙ cong (fst (fst test)) (transportRefl (SqRed⁺ 55 3 (SqRed⁺ 51 4 u51)) ∙ z)
    ∙ pres1 (snd (fst test)))
    where
    module A = Window 50 7
    word : Word
    word = 3 ∷ 4 ∷ []
    value : Word → Bool
    value (7 ∷ []) = true
    value _ = false
    test : Σ[ χ ∈ A.Test ] A.Acts χ value
    test = A.extend (SingleEMBasis.Window.extend 50 7 (43 , refl)) value
    module E = A.Read (fst test) value (snd test)

private module One = BinaryLineKernel.At (H (K 53) 53) (At.red-two (K 53) 53) u53 using (line)
module Two = BinaryLineKernel.At (H (K 51) 53) (At.red-two (K 51) 53) (SqRed⁺ 51 2 u51)
module First = BinaryLineKernel.At (H (K 55) 56) (At.red-two (K 55) 56) (SqRed⁺ 55 1 u55)
  using (line)

abstract
  cases₀ : (y : fst (H (K 53) 53)) → has One.line y
  cases₀ = Window.all 52 0 (SingleEMBasis.Window.generate 52 0 (52 , refl))
    (has One.line) (prop One.line) (base One.line) (add One.line)
    (T.∣ inr (sym (Window.on-point 52 0 [] refl) ∙ transportRefl u53) ∣₁ , tt)

  cases₂ : (y : fst (H (K 51) 53)) → has Two.line y
  cases₂ = Window.all 50 2 (SingleEMBasis.Window.generate 50 2 (48 , refl))
    (has Two.line) (prop Two.line) (base Two.line) (add Two.line)
    (T.∣ inr (sym (Window.on-point 50 2 (2 ∷ []) refl) ∙ transportRefl (SqRed⁺ 51 2 u51)) ∣₁ , tt)

  cases₁ : (y : fst (H (K 55) 56)) → has First.line y
  cases₁ = Window.all 54 1 (SingleEMBasis.Window.generate 54 1 (53 , refl))
    (has First.line) (prop First.line) (base First.line) (add First.line)
    (T.∣ inr (sym (Window.on-point 54 1 (1 ∷ []) refl) ∙ transportRefl (SqRed⁺ 55 1 u55)) ∣₁ , tt)

  avoid : (y : fst (H (K 53) 53)) →
    ¬ (SqRed⁺ 54 2 (SqRed⁺ 53 1 y) ≡ SqRed⁺ 55 1 (SqRed⁺ 53 2 u53))
  avoid y z = true≢false (sym top ∙ sym (cong (fst (fst test)) z) ∙ low)
    where
    module A = Window 52 3
    value : Word → Bool
    value (3 ∷ []) = true
    value _ = false
    test : Σ[ χ ∈ A.Test ] A.Acts χ value
    test = A.extend (SingleEMBasis.Window.extend 52 3 (49 , refl)) value
    module E = A.Read (fst test) value (snd test)
    top : fst (fst test) (SqRed⁺ 55 1 (SqRed⁺ 53 2 u53)) ≡ true
    top = cong (fst (fst test)) (sym (transportRefl (SqRed⁺ 55 1 (SqRed⁺ 53 2 u53))))
      ∙ E.project (1 ∷ 2 ∷ []) refl ∙ E.compute 3 (1 ∷ 2 ∷ []) tt
    low : fst (fst test) (SqRed⁺ 54 2 (SqRed⁺ 53 1 y)) ≡ false
    low = T.rec (SteenrodCoefficient.B.is-set _ _) (λ where
      (inl p) → cong (fst (fst test)) (cong (λ z → SqRed⁺ 54 2 (SqRed⁺ 53 1 z)) p ∙ zero-row)
        ∙ pres1 (snd (fst test))
      (inr p) → cong (fst (fst test))
        (cong (λ z → SqRed⁺ 54 2 (SqRed⁺ 53 1 z)) p ∙ sym (transportRefl (SqRed⁺ 54 2 (SqRed⁺ 53 1 u53))))
        ∙ E.project (2 ∷ 1 ∷ []) refl ∙ E.compute 3 (2 ∷ 1 ∷ []) tt) (cases₀ y)
      where
      zero-row : SqRed⁺ {A = K 53} 54 2 (SqRed⁺ 53 1 (0ₕ∙ 53)) ≡ 0ₕ∙ 56
      zero-row = cong (SqRed⁺ 54 2) (pres1 (snd (SqRed⁺Hom {A = K 53} 53 1)))
        ∙ pres1 (snd (SqRed⁺Hom {A = K 53} 54 2))
