{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module WhiteheadContraction where

-- Transfer the Cubical library's nullhomotopy of the suspended
-- join product to the sphere model, on representatives.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Data.Nat.Base using (ℕ; suc; _+_)
open import Cubical.Data.Sigma using (ΣPathP)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.HITs.Sn.Multiplication using (sphere→Join)
open import Cubical.HITs.Susp using (north; south; merid; Susp∙; suspFun∙; suspFunComp; suspFun)
open import Cubical.HITs.Join using (inl; inr; push)
open import Cubical.Homotopy.Whitehead using ([_∣_]; [_∣_]-pre; _·w_; isConst-Susp·w)
open import Cubical.Homotopy.Group.SuspensionMap using (suspMap)
open import SuspendedClasses using (normalize)

module At (r s : ℕ) {X : Pointed₀}
    (f : S₊∙ (suc (suc r)) →∙ X) (g : S₊∙ (suc (suc s)) →∙ X) where
  private
    n = suc r
    m = suc s
    pre = [_∣_]-pre {n = n} {m = m} f g
    back = sphere→Join n m
    z = _·w_ {A = S₊∙ n} {B = S₊∙ m} f g

    abstract
      link : fst pre ≡ fst z
      link = funExt λ where
        (inl _) → refl
        (inr _) → refl
        (push x y i) → refl

      cone : suspFun∙ (fst pre) ≡ const∙ _ _
      cone = cong suspFun∙ link ∙ isConst-Susp·w {A = S₊∙ n} {B = S₊∙ m} f g

  abstract
    contraction : suspMap (n + m) ([_∣_] {n = n} {m = m} f g) ≡ const∙ _ _
    contraction = sym (normalize (n + m) ([_∣_] {n = n} {m = m} f g))
      ∙ ΣPathP (suspFunComp (fst pre) back , refl)
      ∙ cong {B = λ _ → S₊∙ (suc (suc (n + m))) →∙ Susp∙ (fst X)} (λ y → (fst y ∘ suspFun back) , snd y) cone
