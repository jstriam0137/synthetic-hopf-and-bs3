{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module CubicQuad where

-- On homotopy groups the pointwise sum in EM is the pinch sum.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.Pointed.Homogeneous using (isHomogeneous; isHomogeneousProd; →∙Homogeneous≡)
open import Cubical.Data.Sigma using (≡-×)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.HITs.Sn using (S₊∙)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Group.Base using (π'; π'Gr; π'∘∙Hom; 1π'; ∙Π; ∙Π-rUnit; ∙Π-lUnit; ∙Π∘∙)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_)
open import Cubical.Algebra.AbGroup.Base using (AbGroup)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM; EM∙)
open import Cubical.Homotopy.EilenbergMacLane.GroupStructure using (_+ₖ_; rUnitₖ; lUnitₖ)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isHomogeneousEM)
open import CubicColumn using (quad)

module Add (A : AbGroup ℓ-zero) where
  private
    X = EM∙ A 15
    Y = S₊∙ 15
    n = 14
    hom : isHomogeneous X
    hom = isHomogeneousEM {G = A} 15
    add = _+ₖ_ {G = A} {15}
    μ : (X ×∙ X) →∙ X
    μ = (λ z → add (fst z) (snd z)) , refl
    first second : (X ×∙ X) →∙ X
    first = fst , refl
    second = snd , refl

    pair : (Y →∙ X) → (Y →∙ X) → Y →∙ (X ×∙ X)
    pair f g = (λ x → fst f x , fst g x) , ≡-× (snd f) (snd g)

    zero-map = const∙ Y X

    module At (f g : Y →∙ X) where
      a = pair f zero-map
      b = pair zero-map g

      abstract
        diagonal : ∙Π a b ≡ pair f g
        diagonal = →∙Homogeneous≡ (isHomogeneousProd hom hom)
          (funExt λ y → ≡-× (cong (λ u → fst u y) left) (cong (λ u → fst u y) right))
          where
          left : first ∘∙ ∙Π a b ≡ f
          left = ∙Π∘∙ n a b first ∙ cong₂ ∙Π
            (→∙Homogeneous≡ hom refl) (→∙Homogeneous≡ hom refl) ∙ ∙Π-rUnit f
          right : second ∘∙ ∙Π a b ≡ g
          right = ∙Π∘∙ n a b second ∙ cong₂ ∙Π
            (→∙Homogeneous≡ hom refl) (→∙Homogeneous≡ hom refl) ∙ ∙Π-lUnit g

        pointwise : μ ∘∙ pair f g ≡ ∙Π f g
        pointwise = cong (μ ∘∙_) (sym diagonal) ∙ ∙Π∘∙ n a b μ
          ∙ cong₂ ∙Π (→∙Homogeneous≡ hom (funExt λ y → rUnitₖ {G = A} 15 (fst f y)))
              (→∙Homogeneous≡ hom (funExt λ y → lUnitₖ {G = A} 15 (fst g y)))

    abstract
      four : (f : Y →∙ X) → pos 4 ℤ[ π'Gr 14 X ]· ST.∣ f ∣₂ ≡ ST.∣ (quad A 15 , refl) ∘∙ f ∣₂
      four f = cong ST.∣_∣₂
        (cong (∙Π f) (cong (∙Π f) (cong (∙Π f) (∙Π-rUnit f)
          ∙ sym (At.pointwise f f))
          ∙ sym (At.pointwise f (μ ∘∙ pair f f)))
          ∙ sym (At.pointwise f (μ ∘∙ pair f (μ ∘∙ pair f f)))
          ∙ →∙Homogeneous≡ hom refl)

  abstract
    kill : {F Q : Pointed₀} (j : F →∙ Q) (t : Q →∙ X)
      → T.∥ quad A 15 ∘ fst t ∘ fst j ≡ (λ _ → pt X) ∥₁
      → (x : π' 15 F)
      → pos 4 ℤ[ π'Gr 14 X ]· fst (π'∘∙Hom 14 t) (fst (π'∘∙Hom 14 j) x) ≡ 1π' 15
    kill j t q = ST.elim (λ _ → ST.isSetPathImplicit) λ u →
      four (t ∘∙ (j ∘∙ u)) ∙ T.rec (ST.squash₂ _ _) (λ r →
        cong ST.∣_∣₂ (→∙Homogeneous≡ hom (cong (_∘ fst u) r))) q
