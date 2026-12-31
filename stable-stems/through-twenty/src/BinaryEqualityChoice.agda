{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module BinaryEqualityChoice where

-- When restriction detects loops, fix an equality between two
-- mod-two operations using a comparison on the smaller domain.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
import Cubical.HITs.PropositionalTruncation as T

private module PointedNullChoice where
  -- When restriction detects loops, a chosen null on the smaller
  -- domain specifies a nullhomotopy on the whole domain.
  open import Cubical.Foundations.Pointed.Homogeneous using (isHomogeneous; →∙Homogeneous≡Path)
  open import Cubical.Foundations.Equiv using (_≃_; isEquiv; compEquiv; isPropIsEquiv; invEq)
  open import Cubical.Foundations.Path using (compPathlEquiv)
  open import Cubical.Foundations.GroupoidLaws using (lUnit; rUnit; cong-∙)
  open import Cubical.Foundations.Isomorphism using (invIso; isoToEquiv)
  open import Cubical.Homotopy.Loopspace using (Ω; ΩfunExtIso)

  module Along {A B C : Pointed₀} (s : A →∙ B) (h : isHomogeneous C)
      (test : isEquiv (λ (f : B →∙ Ω C) → f ∘∙ s)) where
    private
      r : (B →∙ C) → (A →∙ C)
      r f = f ∘∙ s
      φ : r (const∙ _ _) ≡ const∙ _ _
      φ i = (λ _ → pt C) , sym (rUnit refl) i

      restrict : (f : B →∙ C) → f ≡ const∙ _ _ → r f ≡ const∙ _ _
      restrict f p = cong r p ∙ φ

      e : (const∙ B C ≡ const∙ B C) ≃ (const∙ A C ≡ const∙ A C)
      e = compEquiv (isoToEquiv (ΩfunExtIso B C))
        (compEquiv ((_∘∙ s) , test) (isoToEquiv (invIso (ΩfunExtIso A C))))

      comparison : (p : const∙ B C ≡ const∙ B C) → φ ∙ fst e p ≡ restrict (const∙ _ _) p
      comparison p = →∙Homogeneous≡Path h _ _ (cong-∙ fst φ (fst e p)
        ∙ sym (lUnit (cong fst (fst e p))) ∙ rUnit (cong fst (cong r p))
        ∙ sym (cong-∙ fst (cong r p) φ))

      abstract
        loops : isEquiv (restrict (const∙ _ _))
        loops = subst isEquiv (funExt comparison) (snd (compEquiv e (compPathlEquiv φ)))

    abstract
      choose : (f : B →∙ C) → T.∥ f ≡ const∙ _ _ ∥₁ →
        f ∘∙ s ≡ const∙ _ _ → f ≡ const∙ _ _
      choose f t = invEq (restrict f , T.rec (isPropIsEquiv _)
        (λ p → subst (λ u → isEquiv (restrict u)) (sym p) loops) t)

open import Cubical.Foundations.Pointed.Homogeneous using (→∙Homogeneous≡)
open import Cubical.Foundations.Equiv using (isEquiv)
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM; 0ₖ)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isHomogeneousEM; EM≃ΩEM+1∙)
open import Cubical.Homotopy.EilenbergMacLane.GroupStructure using (_+ₖ_; rUnitₖ; lUnitₖ; assocₖ)
open import Cubical.Homotopy.EilenbergMacLane.Order2 using (+ₖ≡id-ℤ/2)
open import SuspendedProjectiveClass using (K)

module Along (n : ℕ) {A B : Pointed₀} (s : A →∙ B)
    (test : isEquiv (λ (f : B →∙ K n) → f ∘∙ s)) where
  private
    m = suc n
    Q : Pointed₀ → Type
    Q X = isEquiv (λ (f : B →∙ X) → f ∘∙ s)
    inspect : Q (Ω (K m))
    inspect = subst Q (EM≃ΩEM+1∙ {G = ℤ/2} n) test
    module N = PointedNullChoice.Along s (isHomogeneousEM m) inspect using (choose)
    abstract
      same : (x y : EM ℤ/2 m) → x +ₖ y ≡ 0ₖ m → x ≡ y
      same x y p = sym (rUnitₖ m x)
        ∙ cong (x +ₖ_) (sym (+ₖ≡id-ℤ/2 m y))
        ∙ assocₖ m x y y ∙ cong (_+ₖ y) p ∙ lUnitₖ m y

  abstract
    choose : (f g : B →∙ K m) → T.∥ f ≡ g ∥₁ →
      f ∘∙ s ≡ g ∘∙ s → f ≡ g
    choose f g e a = →∙Homogeneous≡ (isHomogeneousEM m)
      (funExt λ x → same (fst f x) (fst g x) (λ i → fst (null i) x))
      where
      d : B →∙ K m
      d = (λ x → fst f x +ₖ fst g x) , cong₂ _+ₖ_ (snd f) (snd g) ∙ rUnitₖ m _
      null : d ≡ const∙ _ _
      null = N.choose d (T.map (λ p → →∙Homogeneous≡ (isHomogeneousEM m)
        (funExt λ x → cong (_+ₖ fst g x) (λ i → fst (p i) x) ∙ +ₖ≡id-ℤ/2 m _)) e)
        (→∙Homogeneous≡ (isHomogeneousEM m)
          (funExt λ x → cong (_+ₖ fst g (fst s x)) (λ i → fst (a i) x) ∙ +ₖ≡id-ℤ/2 m _))
