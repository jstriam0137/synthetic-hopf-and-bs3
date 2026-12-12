{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module StemSeven.EtaPre where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.GroupoidLaws using (cong-∙; lUnit)
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.HITs.Sn using (S₊; S₊∙)
open import Cubical.HITs.Susp using (north; south; merid; suspFun; toSusp)
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Group.Base
open import Cubical.Homotopy.Group.SuspensionMap using (suspMap)
open import Cubical.Algebra.Group.Morphisms using (GroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (makeIsGroupHom)

module With {m n : ℕ} (β : S₊∙ (suc m) →∙ S₊∙ (suc n)) where
  straight : S₊∙ (suc (suc m)) →∙ S₊∙ (suc (suc n))
  straight = suspFun (fst β) , refl

  to-normal : straight ≡ suspMap m β
  to-normal k .fst north = north
  to-normal k .fst south = merid (pt (S₊∙ (suc n))) (~ k)
  to-normal k .fst (merid a i) =
    compPath-filler (merid (fst β a)) (sym (merid (pt (S₊∙ (suc n))))) k i
  to-normal k .snd = refl

  module At (A : Pointed₀) where
    private
      pre : (S₊∙ (suc (suc n)) →∙ A) → S₊∙ (suc (suc m)) →∙ A
      pre f = (λ x → fst f (suspFun (fst β) x)) , snd f

      loop-naturality : (x : S₊ (suc m)) →
        cong (suspFun (fst β)) (toSusp (S₊∙ (suc m)) x) ≡ toSusp (S₊∙ (suc n)) (fst β x)
      loop-naturality x = cong-∙ (suspFun (fst β)) (merid x) (sym (merid (pt (S₊∙ (suc m)))))
        ∙ cong (λ z → merid (fst β x) ∙ sym (merid z)) (snd β)

      loop-part : (f : S₊∙ (suc (suc n)) →∙ A) (x : S₊ (suc m)) →
        (sym (snd f) ∙∙ cong (fst f) (toSusp (S₊∙ (suc n)) (fst β x)) ∙∙ snd f)
        ≡ (sym (snd f) ∙∙ cong (fst (pre f)) (toSusp (S₊∙ (suc m)) x) ∙∙ snd f)
      loop-part f x = cong (λ p → sym (snd f) ∙∙ cong (fst f) p ∙∙ snd f) (sym (loop-naturality x))

      pre-product : (f g : S₊∙ (suc (suc n)) →∙ A) → pre (∙Π f g) ≡ ∙Π (pre f) (pre g)
      pre-product f g k .fst north = pt A
      pre-product f g k .fst south = pt A
      pre-product f g k .fst (merid x i) = cong₂ _∙_ (loop-part f x) (loop-part g x) k i
      pre-product f g k .snd = refl

      normalized : (f : S₊∙ (suc (suc n)) →∙ A) → pre f ≡ f ∘∙ suspMap m β
      normalized f k .fst x = fst f (fst (to-normal k) x)
      normalized f k .snd = lUnit (snd f) k

    by : GroupHom (π'Gr (suc n) A) (π'Gr (suc m) A)
    fst by = ST.map (_∘∙ suspMap m β)
    snd by = makeIsGroupHom (ST.elim2 (λ _ _ → ST.isSetPathImplicit)
      λ f g → cong ST.∣_∣₂ (sym (normalized (∙Π f g)) ∙ pre-product f g
        ∙ cong₂ ∙Π (normalized f) (normalized g)))

  commute : {A B : Pointed₀} (g : A →∙ B) (x : π' (suc (suc n)) A) →
    fst (π'∘∙Hom (suc m) g) (fst (At.by A) x) ≡
    fst (At.by B) (fst (π'∘∙Hom (suc n) g) x)
  commute g = ST.elim (λ _ → ST.isSetPathImplicit)
    λ f → cong ST.∣_∣₂ (sym (∘∙-assoc g f (suspMap m β)))
