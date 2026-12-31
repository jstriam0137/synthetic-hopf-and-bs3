{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module TodaPostcomposition where

-- Extending across the middle mapping cone commutes with a pointed
-- change of codomain, even if the new first map agrees only by a path.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat.Base using (ℕ; suc)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.HITs.Susp.Base using (north; south; merid)
open import Cubical.Data.Sigma using (ΣPathP)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Group.Base using (π'; π'∘∙Hom)
import HopfInvariantOne.Geometry.CofiberCounit as Cone
import ConeRecovery
import Toda

module Along {m n : ℕ} {B X Y : Pointed₀} (p : X →∙ Y) (v : B →∙ X) (w : B →∙ Y)
  (eq : p ∘∙ v ≡ w) (g : S₊∙ (suc n) →∙ B) (h : S₊∙ (suc m) →∙ S₊∙ (suc n)) where
  private
    module A = Toda.Triple v g h using (Left; Right; extension; coextension; InBracket; value)
    module D = Toda.Triple w g h using (Left; Right; extension; coextension; InBracket; value)
    module C = Cone.PointedArrow g using (quotient; specified-extension-codomain)

  abstract
    extend : (l : A.Left) → Σ[ k ∈ D.Left ] D.extension k ≡ p ∘∙ A.extension l
    extend l = ConeRecovery.For.recover g (p ∘∙ A.extension l) w
      (∘∙-assoc p (A.extension l) C.quotient ∙ cong (p ∘∙_) (C.specified-extension-codomain v l) ∙ eq)

    same : (r : A.Right) → D.coextension r ≡ A.coextension r
    same r = ΣPathP (funExt pointwise , refl)
      where
      pointwise : (x : typ (S₊∙ (suc (suc m)))) → fst (D.coextension r) x ≡ fst (A.coextension r) x
      pointwise north = refl
      pointwise south = refl
      pointwise (merid x i) = refl

    post : (l : A.Left) (r : A.Right) → D.InBracket ST.∣ p ∘∙ (A.extension l ∘∙ A.coextension r) ∣₂
    post l r = let k , e = extend l in T.∣ k , r ,
      cong ST.∣_∣₂ (cong (D.extension k ∘∙_) (same r) ∙ cong (_∘∙ A.coextension r) e ∙ ∘∙-assoc p (A.extension l) (A.coextension r)) ∣₁

    member : (x : π' (suc (suc m)) X) → A.InBracket x →
      D.InBracket (fst (π'∘∙Hom (suc m) p) x)
    member x = T.rec T.squash₁ (λ { (l , r , e) →
      subst (λ u → D.InBracket (fst (π'∘∙Hom (suc m) p) u)) e (post l r) })
