{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module TodaFixedImage where

-- With the left nullhomotopy fixed, a triple bracket has a
-- distinguished image under any homomorphism annihilating the
-- right variation. No choice of a right nullhomotopy is needed.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.GroupoidLaws using (lCancel; rUnit)
open import Cubical.Data.Nat.Base using (ℕ; suc)
open import Cubical.Data.Sigma using (ΣPathP)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as S
open import Cubical.Homotopy.Group.Base using (π'Gr)
open import Cubical.Algebra.Group.Base using (GroupStr; Group₀)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupHom; isInKer)
import TodaTranslation
open S using (∣_∣₂)
open IsGroupHom

module At {m : ℕ} {B C D : Pointed₀}
  (f : C →∙ D) (g : B →∙ C) (h : S₊∙ (suc m) →∙ B) where
  module A = TodaTranslation.For f g h
  open A.K using (LeftNull; RightNull; representative; Classes; value)

  module For {G : Group₀} (test : GroupHom (π'Gr (suc m) D) G)
    (kill : (v : S₊∙ (suc (suc m)) →∙ C) → isInKer test ∣ f ∘∙ v ∣₂)
    (p : LeftNull) (exists : T.∥ RightNull ∥₁) where
    private
      module M = GroupStr (snd (π'Gr (suc m) D))
      module N = GroupStr (snd G)
      read : RightNull → fst G
      read q = fst test (value (p , q))

      abstract
        same : (q r : RightNull) → read q ≡ read r
        same q r = sym (cong (fst test) (
          cong ∣_∣₂ (A.difference p p q r
            ∙ cong (λ z → A.translate (representative p q) z v)
              (cong A.L.map (lCancel p) ∙ A.L.unit))
          ∙ cong (M._· (x M.· ∣ f ∘∙ v ∣₂)) (cong ∣_∣₂ (ΣPathP (refl , sym (rUnit refl))))
          ∙ M.·IdL _)
          ∙ pres· (snd test) x _ ∙ cong (read q N.·_) (kill v) ∙ N.·IdR _)
          where
          x : Classes
          x = value (p , q)
          v : S₊∙ (suc (suc m)) →∙ C
          v = A.R.map (sym q ∙ r)

    image : fst G
    image = T.rec→Set N.is-set read same exists

    abstract
      computes : (q : RightNull) → image ≡ fst test (value (p , q))
      computes q = cong (T.rec→Set N.is-set read same) (T.squash₁ exists T.∣ q ∣₁)
