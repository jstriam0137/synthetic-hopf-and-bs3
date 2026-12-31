{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module NineSuspensionKernel where

-- Factor the kernel of E₉ by [ι₉,ι₉] throughout the proven
-- range of the integral James comparison.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; suc; _+_; +-suc; +-zero)
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv using (_≃_; invEq; secEq; retEq)
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Sum as Sum using (inl; inr)
open import Cubical.HITs.Sn using (S₊∙; sphereConnected)
open import Cubical.HITs.Susp using (toSuspPointed)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Freudenthal using (isConnectedσ)
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.Group.Base using (π'Gr; π'∘∙Hom; 1π')
open import Cubical.Homotopy.Group.SuspensionMap using (suspMapπ'Hom)
open import Cubical.Algebra.Group.Morphisms
open import HopfKernel.AttachmentKernel using (post-surjective)
open import NineLetterFibre using (James; Agreement; extension; module L)
import NineLetterFibre as N
import CriticalSuspension as Critical
import DoubleUnit
import BoundaryGenerators
open IsGroupHom
open ST using (∣_∣₂)

module W = Critical.Square

module Degree (n k : ℕ) (eq : k + suc (suc n) ≡ 33) where
  X = π'Gr (suc n) (S₊∙ 9)
  Y = π'Gr (suc n) (S₊∙ 17)
  E₉ = suspMapπ'Hom {A = S₊∙ 9} (suc n)
  P = π'∘∙Hom (suc n) W.w

  private
    module U = DoubleUnit.On (S₊∙ 17)
    abstract
      loops : isSurjective (π'∘∙Hom (suc n) U.j)
      loops = post-surjective (suc n) U.j (isConnectedFunSubtr ((2 + n) + 1) k _
        (subst (λ z → isConnectedFun z (fst U.j)) (sym (cong (k +_) (+-suc (2 + n) 0 ∙ cong suc (+-zero (2 + n))) ∙ +-suc k (2 + n) ∙ cong suc eq)) (isConnectedComp _ _ 34
          (isConnectedΩ→ 34 (toSuspPointed (S₊∙ 18))
            (isConnectedFunSubtr 35 1 _ (isConnectedσ 17 {A = S₊∙ 18} (sphereConnected 18))))
          (isConnectedσ 16 {A = S₊∙ 17} (sphereConnected 17)))))

      under : (v : S₊∙ 17 →∙ S₊∙ 9) → isInKer W.E ∣ v ∣₂ →
        (x : fst Y) → isInIm P (fst (π'∘∙Hom (suc n) v) x)
      under v p = ST.elim (λ _ → isProp→isSet T.squash₁) λ f →
        Sum.rec
          (λ q → T.∣ 1π' (suc (suc n)) , pres1 (snd P)
            ∙ sym (cong (ST.map (_∘∙ f)) q ∙ cong ∣_∣₂ (constantPointed≡ _ refl)) ∣₁)
          (λ q → T.∣ ∣ f ∣₂ , cong (ST.map (_∘∙ f)) (sym q) ∣₁)
          (W.kernel ∣ v ∣₂ p)

  module On (h : James) (a : Agreement h) where
    module F = N.On h a
    private module Low = L.With h F.j (λ _ → refl) 16
    module Top = L.With h F.j (λ _ → refl) (suc n)
    module Exact = L.Degree h F.j (λ _ → refl) (suc n) (F.RangeOf.comparison n k eq)
    private module B = BoundaryGenerators.At h F.j U.j (isConnectedSubtr 3 7 F.first)

    private
      lo : _ ≃ _
      lo = fst Low.include , F.RangeOf.comparison 15 16 refl
      hi : _ ≃ _
      hi = fst Top.include , F.RangeOf.comparison n k eq
      abstract
        onto : isSurjective Low.include
        onto x = T.∣ invEq lo x , secEq lo x ∣₁

        mono : isMono Top.include
        mono {x} {y} p = sym (retEq hi x) ∙ cong (invEq hi) p ∙ retEq hi y

        identify : (v : S₊∙ 17 →∙ S₊∙ 9) → B.Bottom v → isInKer W.E ∣ v ∣₂
        identify v z = Low.square ∣ v ∣₂ ∙ cong (Iso.fun Low.adj) z ∙ pres1 (snd (L.Source.up 16))

      module Image = B.Into (suc n) onto loops mono

    abstract
      factors : (x : fst X) → isInKer E₉ x → isInIm P x
      factors x z = T.rec T.squash₁ (λ { (v , t , m) → T.rec T.squash₁ (λ { (u , b) →
        subst (isInIm P) b (under v (identify v t) u) }) m })
        (Image.kernel x (Top.lower x ∙ cong (Iso.inv Top.adj) z ∙ pres1 (snd (L.Source.down (suc n)))))

  abstract
    kernel : (x : fst X) → isInKer E₉ x → isInIm P x
    kernel x z = T.rec T.squash₁ (λ { (h , p) → On.factors h p x z }) extension
