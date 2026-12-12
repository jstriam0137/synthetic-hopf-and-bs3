{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module FiveSphereFactor where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.GroupoidLaws using (cong-∙; lUnit)
open import Cubical.Data.Bool using (true; false)
open import Cubical.HITs.Sn.Base using (S₊; S₊∙)
open import Cubical.HITs.Susp using (north; south; merid; suspFun; toSusp)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Connected using (isConnectedSuc→isSurjection)
open import Cubical.Homotopy.Group.Base
open import Cubical.Homotopy.Group.Pi4S3.Summary using (π₄S³≡Bool)
open import Cubical.Homotopy.Group.SuspensionMap
  using (suspMap; suspMapπ'Hom; isSurjectiveSuspMap; isConnectedSuspMap)
open import Cubical.Algebra.Group.Instances.Bool using (BoolGroup)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import SuspendedFactorDouble using (SquareZero)

private
  bool-square : SquareZero BoolGroup
  bool-square false = refl
  bool-square true = refl

  four-three-square : SquareZero (π'Gr 3 (S₊∙ 3))
  four-three-square = subst SquareZero (sym π₄S³≡Bool) bool-square

-- Every element of π₅(S⁴) is the suspension of an element of π₄(S³).
five-four-square : SquareZero (π'Gr 4 (S₊∙ 4))
five-four-square y = T.rec (ST.squash₂ _ _)
  (λ { (x , p) → cong (λ z → ·π' 4 z z) (sym p)
    ∙ sym (IsGroupHom.pres· (snd E) x x)
    ∙ cong (fst E) (four-three-square x)
    ∙ IsGroupHom.pres1 (snd E) }) (isSurjectiveSuspMap 1 y)
  where E = suspMapπ'Hom {A = S₊∙ 3} 3

private
  module Pre (β : S₊∙ 6 →∙ S₊∙ 4) where
    pre : (S₊∙ 5 →∙ S₊∙ 4) → S₊∙ 7 →∙ S₊∙ 4
    pre f = (λ x → fst f (suspFun (fst β) x)) , snd f

    natural : (x : S₊ 6) → cong (suspFun (fst β)) (toSusp (S₊∙ 6) x)
                          ≡ toSusp (S₊∙ 4) (fst β x)
    natural x = cong-∙ (suspFun (fst β)) (merid x) (sym (merid (pt (S₊∙ 6))))
              ∙ cong (λ z → merid (fst β x) ∙ sym (merid z)) (snd β)

    loop-part : (f : S₊∙ 5 →∙ S₊∙ 4) (x : S₊ 6) →
      (sym (snd f) ∙∙ cong (fst f) (toSusp (S₊∙ 4) (fst β x)) ∙∙ snd f)
      ≡ (sym (snd f) ∙∙ cong (fst (pre f)) (toSusp (S₊∙ 6) x) ∙∙ snd f)
    loop-part f x = cong (λ p → sym (snd f) ∙∙ cong (fst f) p ∙∙ snd f) (sym (natural x))

    pre-product : (f g : S₊∙ 5 →∙ S₊∙ 4) → pre (∙Π f g) ≡ ∙Π (pre f) (pre g)
    pre-product f g k .fst north = pt (S₊∙ 4)
    pre-product f g k .fst south = pt (S₊∙ 4)
    pre-product f g k .fst (merid x i) = cong₂ _∙_ (loop-part f x) (loop-part g x) k i
    pre-product f g k .snd = refl

    pre-double : (f : S₊∙ 5 →∙ S₊∙ 4)
      → ·π' 6 ST.∣ pre f ∣₂ ST.∣ pre f ∣₂ ≡ 1π' 7
    pre-double f =
      cong ST.∣_∣₂ (sym (pre-product f f))
      ∙ cong (ST.map pre) (five-four-square ST.∣ f ∣₂)

    normalized : (f : S₊∙ 5 →∙ S₊∙ 4) → pre f ≡ f ∘∙ suspMap 5 β
    normalized f k .fst north = fst f north
    normalized f k .fst south = fst f (merid (pt (S₊∙ 4)) (~ k))
    normalized f k .fst (merid a i) = fst f
      (compPath-filler (merid (fst β a)) (sym (merid (pt (S₊∙ 4)))) k i)
    normalized f k .snd = lUnit (snd f) k

-- All pointed S⁷ → S⁵ maps merely desuspend, so the law uses no
-- chosen desuspension as input.
double-through-five : (δ : S₊∙ 7 →∙ S₊∙ 5) (γ : S₊∙ 5 →∙ S₊∙ 4)
  → ·π' 6 ST.∣ γ ∘∙ δ ∣₂ ST.∣ γ ∘∙ δ ∣₂ ≡ 1π' 7
double-through-five δ γ = T.rec (ST.squash₂ _ _) (λ { (β , p) →
  cong (λ z → ·π' 6 ST.∣ z ∣₂ ST.∣ z ∣₂)
    (sym (Pre.normalized β γ ∙ cong (γ ∘∙_) p))
  ∙ Pre.pre-double β γ })
  (isConnectedSuc→isSurjection {n = 1} (isConnectedSuspMap 5 3) δ)
