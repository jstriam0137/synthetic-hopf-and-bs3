{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module CubicPathChoice where

-- Precomposition by degree four kills the ambiguity between two
-- homotopies of the same pair of sphere maps. First translate the
-- endpoints so the question is one of choosing a nullhomotopy.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.GroupoidLaws using (lUnit)
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Sigma using (ΣPathP)
open import Cubical.HITs.Sn using (S₊∙)
open import Cubical.HITs.Susp using (suspFun∙)
import Cubical.HITs.SetTruncation as ST
open ST using (∣_∣₂; ∥_∥₂)
open import Cubical.Homotopy.Group.Base using (π'Gr; π'∘∙Hom; 1π'; ∙Π; -Π; ∙Π-lCancel; ∙Π-lUnit;
  ∙Π-rUnit; ∙Π-assoc; ∙Π-rCancel)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_)
open import HigherStems.ScalarComposition using (degree)
open import HigherStems.SuspendedDegree using (ordinary-source-degree; ordinary-degree-class)
import CubicNullComponents as Components
import PointedShuffle

module For {n : ℕ} (X : Pointed₀)
  (four : (x : fst (π'Gr (suc (suc n)) X)) →
    pos 4 ℤ[ π'Gr (suc (suc n)) X ]· x ≡ 1π' (suc (suc (suc n)))) where
  S = S₊∙ (suc (suc n))
  d : S →∙ S
  d = suspFun∙ (fst (degree n 4))
  private
    module A = PointedShuffle.Pull (degree n 4) X
    abstract
      kills : (u : S₊∙ (suc (suc (suc n))) →∙ X) →
        ∣ u ∘∙ suspFun∙ (fst d) ∣₂ ≡ 1π' (suc (suc (suc n)))
      kills u = cong (fst (π'∘∙Hom (suc (suc n)) u))
        (cong (ST.map (λ v → suspFun∙ (fst v))) (ordinary-degree-class n 4))
        ∙ ordinary-source-degree (suc n) 4 u ∙ four ∣ u ∣₂

      move : (f : S →∙ X) → A.pre f ≡ f ∘∙ d
      move f = ΣPathP (refl , lUnit (snd f))

      pair : (f g : S →∙ X) → ∙Π (f ∘∙ d) (g ∘∙ d) ≡ ∙Π f g ∘∙ d
      pair f g = sym (cong₂ ∙Π (move f) (move g)) ∙ sym (A.pre-product f g) ∙ move (∙Π f g)

      translate : (f g : S →∙ X) → ∙Π (-Π g) f ∘∙ d ≡ const∙ _ _ → f ∘∙ d ≡ g ∘∙ d
      translate f g p = sym (∙Π-assoc a b c ∙ cong (λ z → ∙Π z c)
          (pair g (-Π g) ∙ cong (_∘∙ d) (∙Π-rCancel g)
          ∙ ΣPathP (refl , sym (Cubical.Foundations.GroupoidLaws.rUnit refl))) ∙ ∙Π-lUnit c)
        ∙ cong (∙Π a) (pair (-Π g) f ∙ p) ∙ ∙Π-rUnit a
        where
        a b c : S →∙ X
        a = g ∘∙ d
        b = -Π g ∘∙ d
        c = f ∘∙ d

  abstract
    choose : (f g : S →∙ X) → ∣ f ∣₂ ≡ ∣ g ∣₂ → ∥ f ∘∙ d ≡ g ∘∙ d ∥₂
    choose f g p = ST.map (translate f g) (Components.On.At.choose {D = X} d kills
      (∙Π (-Π g) f) (cong (ST.map (∙Π (-Π g))) p ∙ cong ∣_∣₂ (∙Π-lCancel g)))
