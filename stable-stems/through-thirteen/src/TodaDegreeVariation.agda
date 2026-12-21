{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module TodaDegreeVariation where

-- Changing the first path in ⟨f,g,m⟩ adds m times the class of
-- the loop, with a sign determined by concatenation at the endpoint.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Sigma using (ΣPathP)
open import Cubical.HITs.Sn using (S₊; S₊∙)
open import Cubical.HITs.Susp using (north; south; merid; suspFun∙)
open import Cubical.HITs.SetTruncation using (∣_∣₂)
open import Cubical.Homotopy.Group.Base using (π'Gr; π'∘∙Hom; ∙Π)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_)
open import HigherStems.ScalarComposition using (degree; source-degree)
open import HigherStems.SuspendedDegree using (ordinary-degree-class)
import HigherStems.Toda as Toda
import MeridianTranslation as M

module At {n : ℕ} {B D : Pointed₀} (f : B →∙ D) (g : S₊∙ (suc n) →∙ B) (m : ℕ) where
  private
    h = degree n m
    module S = M.At {n} D
    H = π'Gr (suc n) D
    module G = GroupStr (snd H)
    module V = Toda.Bracket f g h
    open S.Loops D

    opaque
      represent : (p : V.LeftNull) (q : V.RightNull) →
        S.suspension (V.loop p q) ≡ V.representative p q
      represent p q = ΣPathP (funExt (λ { north → refl ; south → refl ; (merid x i) → refl }) , refl)

      restrict : (r : Loop) →
        S.suspension (λ x → at r (fst h x)) ≡ A.map r ∘∙ suspFun∙ (fst h)
      restrict r = ΣPathP (funExt (λ { north → refl ; south → refl ; (merid x i) → refl }) ,
        rUnit refl)

      change : (p : V.LeftNull) (q : V.RightNull) (r : Loop) →
        V.representative (p ∙ sym r) q ≡ ∙Π (A.map r ∘∙ suspFun∙ (fst h)) (V.representative p q)
      change p q r = sym (represent (p ∙ sym r) q)
        ∙ cong S.suspension (funExt expansion)
        ∙ S.split (V.loop p q (pt S.D)) (λ x → at r (fst h x)) (V.loop p q)
          (cong (at r) (snd h) ∙ point r) refl
        ∙ cong₂ ∙Π (restrict r) (represent p q)
        where
        expansion : (x : typ S.D) → V.loop (p ∙ sym r) q x ≡ at r (fst h x) ∙ V.loop p q x
        expansion x = cong (_∙ tail) (cong sym (cong-∙ (λ t → fst t (fst h x)) p (sym r))
          ∙ symDistr front (sym (at r (fst h x))))
          ∙ sym (assoc (at r (fst h x)) (sym front) tail)
          where
          front : fst f (fst g (fst h x)) ≡ pt D
          front = cong (λ z → fst z (fst h x)) p
          tail : fst f (fst g (fst h x)) ≡ pt D
          tail = cong (fst f) (λ i → fst (q i) x) ∙ snd f

  opaque
    translate : (p : V.LeftNull) (q : V.RightNull) (r : Loop) →
      V.value (p ∙ sym r , q) ≡ (pos m ℤ[ H ]· ∣ A.map r ∣₂) G.· V.value (p , q)
    translate p q r = cong ∣_∣₂ (change p q r) ∙ cong (G._· V.value (p , q))
      (cong (fst (π'∘∙Hom (suc n) (A.map r))) (ordinary-degree-class n m)
        ∙ source-degree (suc n) m (A.map r))
