{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module SixthKernelEpsilon where

-- The Whitehead square kills the ησ axis of π₁₉(S¹¹).
-- The remaining axis can be taken to be ε or ν̄.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv using (_≃_; invEq; secEq)
open import Cubical.Data.Sum.Base as Sum using (_⊎_; inl; inr)
open import Cubical.Data.Unit using (tt)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as S
open import Cubical.Homotopy.Group.Base using (π'; π'Gr; π'∘∙Hom; 1π')
open import Cubical.Homotopy.Group.SuspensionMap using (suspMap)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInIm; isInKer; isInjective)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom; GroupEquiv→GroupHom)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤ/2-elim)
open import StableStems.Range using (module Stem)
open import HopfLiftDesuspension using (suspend-composite-at)
open import SixthReflection using (A; E₆)
open import SixthSuspensionKernel using (attaching; trace; module W)
open import EighthClassification using (C₂; Klein; stable; e₁; e₂; ν̄; ση; first; second)
import UnstableClient
import EtaSigma
import Epsilon
import NineProducts
import ConeMarked
open IsGroupHom
open S using (∣_∣₂)

up = GroupEquiv→GroupHom (Stem.step 8 0)
attach = compGroupHom up attaching
wε = fst attach Epsilon.ε

private
  module X = GroupStr (snd A)
  module Y = GroupStr (snd (Stem.G 8 0))
  η = ConeMarked.η₁₀
  σ = EtaSigma.σ₁₁

abstract
  kills-eta : ∣ W.w ∘∙ suspMap 10 η ∣₂ ≡ 1π' 12
  kills-eta = UnstableClient.Six.twelve-mono _
    (cong ∣_∣₂ (suspend-composite-at 10 11 W.w (suspMap 10 η))
      ∙ cong (S.map (_∘∙ suspMap 11 (suspMap 10 η))) W.square-suspends-to-zero
      ∙ cong ∣_∣₂ (constantPointed≡ _ refl))

  kills : isInKer attach ση
  kills = cong (fst attach) (sym EtaSigma.commute)
    ∙ cong (fst attaching) (cong ∣_∣₂ (suspend-composite-at 10 17 η σ))
    ∙ cong ∣_∣₂ (sym (∘∙-assoc W.w (suspMap 10 η) (suspMap 17 σ)))
    ∙ cong (S.map (_∘∙ suspMap 17 σ)) kills-eta
    ∙ cong ∣_∣₂ (constantPointed≡ _ refl)

  same : fst attach ν̄ ≡ wε
  same = sym (cong (fst attach) NineProducts.epsilon ∙ pres· (snd attach) ν̄ ση
    ∙ cong (fst attach ν̄ X.·_) kills ∙ X.·IdR _)

  suspended : (x : fst (Stem.G 8 0)) → isInKer E₆ (fst attach x)
  suspended = S.elim (λ _ → S.isSetPathImplicit) λ g →
    cong ∣_∣₂ (suspend-composite-at 10 18 W.w (suspMap 17 g))
      ∙ cong (S.map (_∘∙ suspMap 18 (suspMap 17 g))) W.square-suspends-to-zero
      ∙ cong ∣_∣₂ (constantPointed≡ _ refl)

private
  Cases : fst A → Type₀
  Cases x = (x ≡ X.1g) ⊎ (x ≡ wε)

  abstract
    table : (v : fst Klein) → Cases (fst attach (fst (fst stable) v))
    table (i , j) = ℤ/2-elim {A = λ b → (c : fst C₂) → P (b , c)}
      (ℤ/2-elim {A = λ c → P ((0 , tt) , c)}
        (inl (cong (fst attach) (pres1 (snd stable)) ∙ pres1 (snd attach)))
        (inl (cong (fst attach) second ∙ kills)))
      (ℤ/2-elim {A = λ c → P ((1 , tt) , c)}
        (inr (cong (fst attach) first ∙ same))
        (inr (cong (fst attach) (pres· (snd stable) e₁ e₂ ∙ cong₂ Y._·_ first second
          ∙ sym NineProducts.epsilon)))) i j
      where
      P : fst Klein → Type₀
      P v = Cases (fst attach (fst (fst stable) v))

    cases : (x : fst (Stem.G 8 1)) → Cases (fst attaching x)
    cases x = subst Cases (cong (fst attaching) (secEq e x)) (table (invEq e x))
      where
      e : fst Klein ≃ fst (Stem.G 8 1)
      e = fst (EighthClassification.eighth-stem 1)

abstract
  kernel : (x : fst A) → isInKer E₆ x → T.∥ Cases x ∥₁
  kernel x p = T.map (λ { (v , t) → subst Cases t (cases v) }) (trace x p)

  injective : wε ≡ 1π' 19 → isInjective E₆
  injective e x p = T.rec (X.is-set _ _) (Sum.rec (λ z → z) (λ z → z ∙ e)) (kernel x p)
