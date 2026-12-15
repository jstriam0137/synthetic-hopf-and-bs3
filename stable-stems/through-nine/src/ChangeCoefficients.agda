{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ChangeCoefficients where

-- A pointed change of positive-degree Eilenberg–Mac Lane target
-- preserves addition. This also applies to the library's integral
-- sphere-truncation model, which is not definitionally EM ℤ n.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous
open import Cubical.Foundations.HLevels
open import Cubical.Data.Nat using (ℕ; suc; +-comm)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Properties using (module GroupTheory)
open import Cubical.Algebra.Group.Morphisms using (GroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (makeIsGroupHom)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_)
open import Cubical.Algebra.AbGroup.Base using (AbGroup; AbGroup→Group)
import Cubical.HITs.Truncation as T
import Cubical.HITs.SetTruncation as S
open import Cubical.Homotopy.Connected using (isConnected; isConnectedPath; isConnectedSubtr)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM; EM∙; hLevelEM)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isHomogeneousEM; isOfHLevel→∙EM)
import Cubical.Homotopy.EilenbergMacLane.GroupStructure as E
open import Cubical.Homotopy.EilenbergMacLane.Order2 using (module EM2)
import Cubical.Cohomology.EilenbergMacLane.Base as H
open import Cubical.ZCohomology.Base using (coHomK; coHomK-ptd)
import Cubical.ZCohomology.GroupStructure as Z
open import Cubical.ZCohomology.Properties using (isConnectedKn)

module On (A : AbGroup ℓ-zero) (n : ℕ) where
  private
    d = suc n
    X = coHomK-ptd d
    Y = EM∙ A d

    below : isProp (X →∙ EM∙ A n)
    below f g = →∙Homogeneous≡ (isHomogeneousEM {G = A} n) (funExt λ x →
        cong (T.rec (hLevelEM A n) (fst f)) (isContr→isProp (isConnectedKn n) T.∣ x ∣ₕ T.∣ pt X ∣ₕ)
      ∙ snd f ∙ sym (snd g)
      ∙ cong (T.rec (hLevelEM A n) (fst g)) (isContr→isProp (isConnectedKn n) T.∣ pt X ∣ₕ T.∣ x ∣ₕ))

    sets : (y : typ Y) → isSet (X →∙ (typ Y , y))
    sets y = subst (λ B → isSet (X →∙ B)) (isHomogeneousEM {G = A} d y)
      (isOfHLevel→∙EM n 0 below)

  module Map (f : X →∙ Y) where
    private
      l r : (x : typ X) → X →∙ (typ Y , fst f x)
      fst (l x) y = fst f (Z._+ₖ_ {n = d} x y)
      snd (l x) = cong (fst f) (Z.rUnitₖ d x)
      fst (r x) y = E._+ₖ_ {G = A} {n = d} (fst f x) (fst f y)
      snd (r x) = cong (λ z → E._+ₖ_ {G = A} {n = d} (fst f x) z) (snd f) ∙ E.rUnitₖ d _

      at-zero : l (pt X) ≡ r (pt X)
      at-zero = →∙Homogeneous≡ (λ z → sym (isHomogeneousEM {G = A} d (fst f (pt X)))
        ∙ isHomogeneousEM {G = A} d z) (funExt λ y → cong (fst f) (Z.lUnitₖ d y)
          ∙ sym (E.lUnitₖ d _)
          ∙ cong (λ z → E._+ₖ_ {G = A} {n = d} z (fst f y)) (sym (snd f)))

    abstract
      law : (x : typ X) → l x ≡ r x
      law x = T.rec (sets (fst f x) _ _) (λ p → subst (λ z → l z ≡ r z) p at-zero)
        (fst (isConnectedPath 1 (isConnectedSubtr 2 n
          (subst (λ k → isConnected k (typ X)) (+-comm 2 n) (isConnectedKn n))) (pt X) x))

    induced : (B : Type₀) → GroupHom (Z.coHomGr d B) (AbGroup→Group (H.coHomGr d A B))
    fst (induced B) = S.map (λ g b → fst f (g b))
    snd (induced B) = makeIsGroupHom (S.elim2 (λ _ _ → S.isSetPathImplicit) λ g h →
      cong S.∣_∣₂ (funExt λ b → cong (λ k → fst k (h b)) (law (g b))))

  module ModTwo (two : (x : fst A) →
    pos 2 ℤ[ AbGroup→Group A ]· x ≡ GroupStr.1g (snd (AbGroup→Group A))) where
    private
      G = AbGroup→Group A
      module P = GroupStr (snd G)
      fixed : (x : fst A) → P.inv x ≡ x
      fixed x = sym (GroupTheory.invUniqueR G (sym (cong (x P.·_) (P.·IdR x)) ∙ two x))
      module K = EM2 A fixed

    double : (B : Type₀) → (x : H.coHom d A B) →
      GroupStr._·_ (snd (AbGroup→Group (H.coHomGr d A B))) x x ≡ H.0ₕ d
    double B = S.elim (λ _ → S.isSetPathImplicit) λ g → cong S.∣_∣₂
      (funExt λ b → cong (λ z → E._+ₖ_ {G = A} {n = d} (g b) z) (sym (K.-ₖConst n (g b)))
        ∙ E.rCancelₖ d _)
