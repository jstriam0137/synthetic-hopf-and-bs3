{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module BoundaryGenerators where

-- When loops lift along e, a bottom-degree calculation determines
-- the entire boundary image. Only surjectivity of i at the bottom
-- and injectivity at the top are needed.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.HLevels using (isPropΠ)
open import Cubical.Foundations.Pointed.Fiber using (fiber∙)
open import Cubical.Data.Nat.Base using (ℕ; suc)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.Homotopy.Group.Base using (π'; π'∘∙Hom)
open import Cubical.Homotopy.Connected using (isConnected)
open import Cubical.Algebra.Group.Morphisms
open import HopfInvariantOne.Geometry.FiberSquareNaturality using (boundary; projection)
import LoopFibreClasses as F
open ST using (∣_∣₂)

module At {A X Y : Pointed₀} {r : ℕ} (h : X →∙ Y) (i : A →∙ fiber∙ h)
  (e : S₊∙ (suc r) →∙ Ω Y) (c : isConnected 3 (typ (fiber∙ h))) where
  private
    d = boundary h
    p = projection h
    base = π'∘∙Hom r i
    D = S₊∙ (suc r)
    Mark : (D →∙ A) → Type₀
    Mark v = ∣ i ∘∙ v ∣₂ ≡ ∣ d ∘∙ e ∣₂

  Bottom : (D →∙ A) → Type₀
  Bottom v = isInKer (π'∘∙Hom r p) ∣ i ∘∙ v ∣₂

  private
    abstract
      choose : isSurjective base → T.∥ Σ[ v ∈ (D →∙ A) ] Mark v ∥₁
      choose onto = T.rec T.squash₁ (λ { (v , t) → T.map
        (λ { (u , b) → u , cong (fst base) b ∙ t }) (repr v) }) (onto ∣ d ∘∙ e ∣₂)
        where
        repr : (x : π' (suc r) A) → T.∥ Σ[ v ∈ (D →∙ A) ] ∣ v ∣₂ ≡ x ∥₁
        repr = ST.elim (λ _ → isProp→isSet T.squash₁) λ f → T.∣ f , refl ∣₁

      projects : (v : D →∙ A) → Mark v → Bottom v
      projects v q = cong (fst (π'∘∙Hom r p)) q ∙ cong ∣_∣₂ (constantPointed≡ _ refl)

  module Into (n : ℕ) (bottom : isSurjective base)
    (loops : isSurjective (π'∘∙Hom n e)) (mono : isMono (π'∘∙Hom n i)) where
    private
      incl = π'∘∙Hom n i
      P = π'∘∙Hom n p
      B = π'∘∙Hom n d
      abstract
        factors : (v : D →∙ A) → Mark v → (x : π' (suc n) D) →
          fst incl (fst (π'∘∙Hom n v) x) ≡ fst B (fst (π'∘∙Hom n e) x)
        factors v q = ST.elim (λ _ → ST.isSetPathImplicit) λ g →
          cong ∣_∣₂ (sym (∘∙-assoc i v g)) ∙ cong (ST.map (_∘∙ g)) q
          ∙ cong ∣_∣₂ (∘∙-assoc d e g)

    abstract
      kernel : (x : π' (suc n) A) → isInKer P (fst incl x) →
        T.∥ Σ[ v ∈ (D →∙ A) ] Bottom v × isInIm (π'∘∙Hom n v) x ∥₁
      kernel = ST.elim (λ _ → isProp→isSet (isPropΠ λ _ → T.squash₁)) λ x z →
        T.map (λ { (v , q) → v , projects v q , T.rec T.squash₁ (λ { (g , u) →
          T.map (λ { (y , t) → y , mono (factors v q y ∙ cong (fst B) t ∙ u) })
            (loops ∣ g ∣₂) }) (F.factors h c (i ∘∙ x) z) }) (choose bottom)
