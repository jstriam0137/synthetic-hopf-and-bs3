{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module AttainedNull where

-- A reference component after postcomposition, accompanied by the
-- mere fact that it comes from an actual nullhomotopy upstairs.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Foundations.GroupoidLaws using (lUnit; rUnit; lCancel; rCancel; assoc; symDistr; cong-∙)
open import Cubical.Foundations.Path using (compPathl-cancel; compPathr-cancel)
open import Cubical.Data.Nat.Base using (ℕ; suc; zero; _+_)
open import Cubical.Data.Sigma using (ΣPathP)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.HITs.Susp using (north; south; merid; Susp∙; suspFun∙; suspFun)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as T
open ST using (∣_∣₂; ∥_∥₂)

open import Cubical.Foundations.HLevels using (isSetΣSndProp)
open import Cubical.Data.Sigma using (Σ≡Prop)
open import NullComponents using (Null; module Push)

module At {X Y Z : Pointed₀} (a : Y →∙ Z) where
  Origin : (X →∙ Y) → Type₀
  Origin x = Σ[ v ∈ ∥ Null (a ∘∙ x) ∥₂ ]
    T.∥ Σ[ p ∈ Null x ] ∣ Push.push a x p ∣₂ ≡ v ∥₁

  abstract
    set : (x : X →∙ Y) → isSet (Origin x)
    set x = isSetΣSndProp ST.squash₂ (λ _ → T.squash₁)

    from : (x : X →∙ Y) → ∥ Null x ∥₂ → Origin x
    from x = ST.rec (set x) λ p → ∣ Push.push a x p ∣₂ , T.∣ p , refl ∣₁

  module Pull {A : Type₀} (b : A → X →∙ Y)
    (same : {x y : A} (p q : x ≡ y) →
      ∣ cong (λ z → a ∘∙ b z) p ∣₂ ≡ ∣ cong (λ z → a ∘∙ b z) q ∣₂) where
    abstract
      transport-null : (x y : A) → ∣ x ∣₂ ≡ ∣ y ∣₂ → ∥ Null (b y) ∥₂ → Origin (b x)
      transport-null x y e = ST.rec (set (b x)) λ s →
        T.rec→Set (set (b x)) (λ p → reached p s) (λ p q → unique p q s)
          (Iso.fun ST.PathIdTrunc₀Iso e)
        where
        F : (X →∙ Y) → X →∙ Z
        F = a ∘∙_
        v : F (const∙ _ _) ≡ const∙ _ _
        v = snd (post∘∙ X a)
        reached : (p : x ≡ y) (s : Null (b y)) → Origin (b x)
        reached p s = ∣ Push.push a (b x) (cong b p ∙ s) ∣₂ , T.∣ (cong b p ∙ s) , refl ∣₁
        unique : (p q : x ≡ y) (s : Null (b y)) → reached p s ≡ reached q s
        unique p q s = Σ≡Prop (λ _ → T.squash₁)
          (cong ∣_∣₂ (cong (_∙ v) (cong-∙ F (cong b p) s))
            ∙ cong (ST.map (λ z → (z ∙ cong F s) ∙ v)) (same p q)
            ∙ cong ∣_∣₂ (cong (_∙ v) (sym (cong-∙ F (cong b q) s))))
