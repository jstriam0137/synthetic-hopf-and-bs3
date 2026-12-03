{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Geometry.SmashTotalConePartialNulls where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.GroupoidLaws using (cong-∙; rUnit; lUnit)
open import Cubical.HITs.Pushout.Base using (inr)
open import Cubical.HITs.SmashProduct.Base using (_⋀→∙_; _⋀∙_)
open import Cubical.HITs.SmashProduct.SymmetricMonoidal using (⋀→∙-comp)
import HopfInvariantOne.Geometry.SmashTotalConeZeroTracks as Zero
import HopfInvariantOne.Geometry.CofiberCounit as Cof
import HopfInvariantOne.Geometry.PointedPushout as P
import HopfInvariantOne.Geometry.PointedPushoutNull as Null
import HopfInvariantOne.Geometry.PointedPushoutNaturality as Post

module Right {ℓ : Level} (X : Pointed ℓ) {C D : Pointed ℓ} (g : C →∙ D) where
  module G = Cof.PointedArrow g using (Cofiber; quotient; quotient-null)
  module N = Zero.Target X G.Cofiber using (module R; right)
  d = idfun∙ X ⋀→∙ G.quotient
  v = idfun∙ X ⋀→∙ g
  private
    t = sym (⋀→∙-comp (idfun∙ X) (idfun∙ X) g G.quotient)
    w = cong (_⋀→∙ (G.quotient ∘∙ g)) (∘∙-idʳ (idfun∙ X))
    p = cong (idfun∙ X ⋀→∙_) G.quotient-null
    z = N.R.null C (idfun∙ X)
  null : d ∘∙ v ≡ const∙ (X ⋀∙ C) (X ⋀∙ G.Cofiber)
  null = (t ∙ w) ∙ p ∙ z
  pure : (x : typ X) (y : typ C) → cong (λ k → k .fst (inr (x , y))) null ≡
    N.right x (cong (λ j → j .fst y) G.quotient-null)
  pure x y = cong-∙ ev (t ∙ w) (p ∙ z) ∙ cong₂ _∙_ (cong-∙ ev t w ∙ sym (rUnit refl)) (cong-∙ ev p z) ∙ sym (lUnit _)
    where ev = λ k → k .fst (inr (x , y))

module Left {ℓ : Level} {A B : Pointed ℓ} (f : A →∙ B) (X : Pointed ℓ) where
  module F = Cof.PointedArrow f using (Cofiber; quotient; quotient-null)
  module N = Zero.Target F.Cofiber X using (module L; left)
  d = F.quotient ⋀→∙ idfun∙ X
  u = f ⋀→∙ idfun∙ X
  private
    t = sym (⋀→∙-comp f F.quotient (idfun∙ X) (idfun∙ X))
    w = cong ((F.quotient ∘∙ f) ⋀→∙_) (∘∙-idʳ (idfun∙ X))
    p = cong (_⋀→∙ idfun∙ X) F.quotient-null
    z = N.L.null A (idfun∙ X)
  null : d ∘∙ u ≡ const∙ (A ⋀∙ X) (F.Cofiber ⋀∙ X)
  null = (t ∙ w) ∙ p ∙ z
  pure : (x : typ A) (y : typ X) → cong (λ k → k .fst (inr (x , y))) null ≡
    N.left y (cong (λ j → j .fst x) F.quotient-null)
  pure x y = cong-∙ ev (t ∙ w) (p ∙ z) ∙ cong₂ _∙_ (cong-∙ ev t w ∙ sym (rUnit refl)) (cong-∙ ev p z) ∙ sym (lUnit _)
    where ev = λ k → k .fst (inr (x , y))

module At {ℓ : Level} {A B C D : Pointed ℓ} (f : A →∙ B) (g : C →∙ D) where
  module L = Right A g
  module R = Left f C
  a = idfun∙ A ⋀→∙ g
  b = f ⋀→∙ idfun∙ C
  module U = P.Universal a b
  module N = Post.Construction a b using (restrict; restrict-rec)
  Z = A ⋀∙ L.G.Cofiber
  W = R.F.Cofiber ⋀∙ C
  left-data : P.Cocone a b Z
  left-data = L.d , const∙ (B ⋀∙ C) Z , (L.null ∙ sym (Null.constant-compose b))
  right-data : P.Cocone a b W
  right-data = const∙ (A ⋀∙ D) W , R.d , (Null.constant-compose a ∙ sym R.null)
  left = U.rec Z left-data
  right = U.rec W right-data
  left-coordinates : N.restrict Z left ≡ left-data
  left-coordinates = N.restrict-rec Z left-data
  right-coordinates : N.restrict W right ≡ right-data
  right-coordinates = N.restrict-rec W right-data
