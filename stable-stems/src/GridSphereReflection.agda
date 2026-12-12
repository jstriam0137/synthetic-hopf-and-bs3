{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module GridSphereReflection where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Sigma using (ΣPathP)
open import Cubical.Foundations.GroupoidLaws using (cong-∙; symDistr)
open import Cubical.HITs.Sn using (S₊; S₊∙; invSphere'; invSphere'≡; σS; σ-invSphere)
open import Cubical.HITs.Susp using (north; south; merid; suspFun)
open import Cubical.Homotopy.Group.Base using (-Π)
open import Cubical.Homotopy.Group.SuspensionMap using (suspMap)

-- The pointed co-H inverse of the identity, in the sphere convention of π'.
reflection : S₊∙ 4 →∙ S₊∙ 4
reflection = invSphere' , refl

reflection-is-negative-id : reflection ≡ -Π (idfun∙ (S₊∙ 4))
reflection-is-negative-id = ΣPathP (funExt (λ { north → refl ; south → refl ; (merid a i) → refl }) , refl)

module Suspended (f : S₊∙ 7 →∙ S₊∙ 4) where
  private
    straight : S₊∙ 8 →∙ S₊∙ 5
    straight = suspFun (fst f) , refl

    normalize : straight ≡ suspMap 6 f
    normalize k .fst north = north
    normalize k .fst south = merid (pt (S₊∙ 4)) (~ k)
    normalize k .fst (merid a i) = compPath-filler (merid (fst f a)) (sym (merid (pt (S₊∙ 4)))) k i
    normalize k .snd = refl

    natural : (a : S₊ 7) → cong (fst straight) (σS a) ≡ σS (fst f a)
    natural a = cong-∙ (fst straight) (merid a) (sym (merid (pt (S₊∙ 7))))
      ∙ cong (λ t → merid (fst f a) ∙ sym (merid t)) (snd f)

    reverse-meridian : (a : S₊ 7) → σS (fst reflection (fst f a)) ≡ sym (cong (fst straight) (σS a))
    reverse-meridian a = cong σS (invSphere'≡ (fst f a)) ∙ σ-invSphere 3 (fst f a) ∙ cong sym (sym (natural a))

    compare : suspMap 6 (reflection ∘∙ f) ≡ -Π straight
    compare k .fst north = north
    compare k .fst south = north
    compare k .fst (merid a i) = reverse-meridian a k i
    compare k .snd = refl

  reflected-suspension : suspMap 6 (reflection ∘∙ f) ≡ -Π (suspMap 6 f)
  reflected-suspension = compare ∙ cong -Π normalize
