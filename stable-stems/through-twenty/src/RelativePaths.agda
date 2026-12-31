{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module RelativePaths where

-- If f is an equivalence on second loops, paths in each fibre
-- form a set. Such a path is uniquely determined by the component
-- of its underlying path. No assumption on π₁(f) is made.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Foundations.GroupoidLaws using (rUnit)
open import Cubical.Foundations.Path using (PathP≡doubleCompPathˡ)
open import Cubical.Data.Sigma using (ΣPathP)
open import Cubical.Functions.Embedding using (PathP≡fibCong)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as S

module First {A B : Type₀} (f : A → B)
  (e : (x : A) → isEquiv (cong {x = x} {y = x} f)) where
  private
    loops : (x : A) → isContr (Path (fiber f (f x)) (x , refl) (x , refl))
    loops x = subst isContr (sym (PathP≡fibCong {w = x} {x = x} {f = f} refl))
      (equiv-proof (e x) refl)

    same : (x : A) (b : B) (p q : f x ≡ b) → Path (fiber f b) (x , p) (x , q)
    same x b p q = J (λ u r → (v : f x ≡ u) → Path (fiber f u) (x , r) (x , v))
      (λ v → let a = fst (equiv-proof (e x) (sym v))
             in ΣPathP (fst a , subst (λ u → PathP (λ i → u i ≡ f x) refl v)
                  (sym (snd a)) (subst (λ X → X) (sym (PathP≡doubleCompPathˡ (sym v) refl v refl))
                    (doubleCompPath≡compPath v refl refl ∙ cong (v ∙_) (sym (rUnit refl)) ∙ sym (rUnit v))))) p q

  abstract
    set : (b : B) → isSet (fiber f b)
    set b = isOfHLevelΩ→isOfHLevel 0 λ { (x , p) →
      J (λ u v → isProp (Path (fiber f u) (x , v) (x , v)))
        (isContr→isProp (loops x)) p }

    inject : (b : B) (u v : fiber f b) → S.∣ fst u ∣₂ ≡ S.∣ fst v ∣₂ → u ≡ v
    inject b (x , p) (y , q) t = T.rec (set b _ _)
      (λ h → J (λ u _ → (r : f u ≡ b) → Path (fiber f b) (x , p) (u , r))
        (same x b p) h q) (Iso.fun S.PathIdTrunc₀Iso t)

Second : {A B : Type₀} (f : A → B) → Type
Second {A} f = (x : A) (p : x ≡ x) → isEquiv (cong {x = p} {y = p} (cong f))

module Twice {A B : Type₀} (f : A → B) (e : Second f) where
  private
    module At (x : A) where
      E = (cong {x = x} {y = x} f)
      module U = First E (e x)
      z : fiber f (f x)
      z = x , refl

      take : z ≡ z → fiber E refl
      take p = cong fst p , λ i j → snd (p j) i
      put : fiber E refl → z ≡ z
      put t i = fst t i , λ j → snd t j i

      sets : isSet (z ≡ z)
      sets = isOfHLevelRetract 2 take put (λ _ → refl) (U.set refl)

      inj : (p : z ≡ z) → S.∣ cong fst p ∣₂ ≡ S.∣ cong fst (refl {x = z}) ∣₂ → p ≡ refl
      inj p t = cong put (U.inject refl (take p) (take refl) t)

  abstract
    small : (b : B) → isGroupoid (fiber f b)
    small b = isOfHLevelΩ→isOfHLevel 1 λ { (x , p) →
      J (λ u v → isSet (Path (fiber f u) (x , v) (x , v))) (At.sets x) p }

    inject : {b : B} {u v : fiber f b} (p q : u ≡ v) →
      S.∣ cong fst p ∣₂ ≡ S.∣ cong fst q ∣₂ → p ≡ q
    inject {u = x , t} p q = J (λ v r → (s : _ ≡ v) →
      S.∣ cong fst s ∣₂ ≡ S.∣ cong fst r ∣₂ → s ≡ r)
      (J (λ b a → (s : Path (fiber f b) (x , a) (x , a)) →
        S.∣ cong fst s ∣₂ ≡ S.∣ refl ∣₂ → s ≡ refl)
        (At.inj x) t) q p
