{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module StemSeven.HistRunFlip where

-- Adapt the sphere reflection comparison to S¹⁵ → S⁸.
-- Reflecting both spheres changes the Hopf invariant's sign
-- while fixing the suspension class.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.GroupoidLaws using (cong-∙)
open import Cubical.Data.Int using (-_)
open import Cubical.HITs.Sn using (S₊; S₊∙; invSphere'≡; σS; σ-invSphere)
open import Cubical.HITs.Susp using (north; south; merid; suspFun)
open import Cubical.HITs.SetTruncation using (∣_∣₂)
open import Cubical.Homotopy.Group.Base using (-Π)
open import Cubical.Homotopy.Group.SuspensionMap using (suspMap)
open import Cubical.Algebra.Group.Morphisms using (module IsGroupHom)
open import Cubical.Algebra.Group.Properties using (module GroupTheory)
open import StemSeven.SuspensionZero using (reflection; module Compare)
open import StemSeven.Projection using (Projection; G; module W)
open import StemSeven.Reduction using (H; module GG)

flip : Projection → Projection
flip f = -Π (reflection ∘∙ f)

module On (f : Projection) where
  private
    straight : S₊∙ 16 →∙ S₊∙ 9
    straight = suspFun (fst f) , refl

    normalize : straight ≡ suspMap 14 f
    normalize k .fst north = north
    normalize k .fst south = merid (pt (S₊∙ 8)) (~ k)
    normalize k .fst (merid a i) = compPath-filler (merid (fst f a)) (sym (merid (pt (S₊∙ 8)))) k i
    normalize k .snd = refl

    natural : (a : S₊ 15) → cong (fst straight) (σS a) ≡ σS (fst f a)
    natural a = cong-∙ (fst straight) (merid a) (sym (merid (pt (S₊∙ 15))))
      ∙ cong (λ t → merid (fst f a) ∙ sym (merid t)) (snd f)

    reverse-meridian : (a : S₊ 15) → σS (fst reflection (fst f a)) ≡ sym (cong (fst straight) (σS a))
    reverse-meridian a = cong σS (invSphere'≡ (fst f a)) ∙ σ-invSphere 7 (fst f a) ∙ cong sym (sym (natural a))

    compare : suspMap 14 (reflection ∘∙ f) ≡ -Π straight
    compare k .fst north = north
    compare k .fst south = north
    compare k .fst (merid a i) = reverse-meridian a k i
    compare k .snd = refl

  abstract
    stable : fst W.E ∣ flip f ∣₂ ≡ fst W.E ∣ f ∣₂
    stable = IsGroupHom.presinv (snd W.E) ∣ reflection ∘∙ f ∣₂
      ∙ cong GG.inv (cong ∣_∣₂ (compare ∙ cong -Π normalize))
      ∙ GroupTheory.invInv G (fst W.E ∣ f ∣₂)

    sign : fst H ∣ flip f ∣₂ ≡ - fst H ∣ f ∣₂
    sign = IsGroupHom.presinv (snd H) ∣ reflection ∘∙ f ∣₂
      ∙ cong -_ (Compare.reflection-preserves-invariant f)

