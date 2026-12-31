{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module TestEmbedding where

-- In the first degree above an equivalence test, it suffices to
-- know that the source cohomology group vanishes. We use the loop
-- calculation at all basepoints of the unrestricted mapping space.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.GroupoidLaws using (lUnit)
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Isomorphism using (Iso; iso; isoToEquiv; invIso)
open import Cubical.Functions.Embedding using (isEmbedding)
open import Cubical.Functions.Surjection using (isEmbedding×isSurjection→isEquiv)
open import Cubical.Data.Nat.Base using (ℕ; suc)
open import Cubical.Data.Sigma using (ΣPathP; Σ-cong-equiv-snd)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.Foundations.Pointed.Homogeneous using (isHomogeneous)
open import Cubical.Algebra.AbGroup.Base using (AbGroup)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM; EM∙)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (EM≃ΩEM+1∙; isHomogeneousEM)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHom≅coHomRed)
open import PointedEmbedding using (based; based-embedding)
open import FibreCohomology using (pull)
open import ColumnShift using (Connected)
open import DesuspendTest using (Test)

private
  module Over (A : Pointed₀) (Z : Type) where
    D = Σ[ z ∈ Z ] (A →∙ (Z , z))
    bundle : Iso (typ A → Z) D
    Iso.fun bundle f = f (pt A) , f , refl
    Iso.inv bundle u = fst (snd u)
    Iso.ret bundle f = refl
    Iso.sec bundle (z , f , p) i = p i , f , λ j → p (i ∧ j)

module _ {X Y : Type} (x : X) (f : X → Y) where
  private
    X₀ Y₀ : Pointed₀
    X₀ = X , x
    Y₀ = Y , f x

  abstract
    unpoint : (Z : Pointed₀) → isHomogeneous Z → isEquiv (based x f Z) → isEquiv (pull f (typ Z))
    unpoint Z hom h = snd (compEquiv (isoToEquiv (Over.bundle Y₀ (typ Z)))
      (compEquiv (Σ-cong-equiv-snd λ z → based x f (typ Z , z) ,
        subst (λ q → isEquiv (based x f q)) (hom z) h)
        (isoToEquiv (invIso (Over.bundle X₀ (typ Z))))))

module _ {X Y : Pointed₀} where
  abstract
    forget : (g : X →∙ Y) (Z : Pointed₀) → isHomogeneous Z → Test g Z →
      isEquiv (pull (fst g) (typ Z))
    forget (f , p) Z h = J (λ y q → Test {A = X} {B = typ Y , y} (f , q) Z →
      isEquiv (pull f (typ Z))) (λ e → unpoint (pt X) f Z h
        (subst isEquiv (funExt λ a → ΣPathP (refl , sym (lUnit (snd a)))) e)) p

module For {X Y : Pointed₀} (f : X →∙ Y) (A : AbGroup ℓ-zero) (n : ℕ) where
  Z = EM∙ A (suc n)
  R = pull (fst f) (typ Z)
  private
    dep : (typ Y → Type) → Type
    dep P = isEquiv (λ (a : (y : typ Y) → P y) (x : typ X) → a (fst f x))

    up : Test f (EM∙ A n) → (g : typ Y → typ Z) → isEquiv (cong {x = g} {y = g} R)
    up e g = snd (compEquiv (isoToEquiv start) (compEquiv (_ , subst dep path
      (forget f (EM∙ A n) (isHomogeneousEM n) e)) (isoToEquiv end)))
      where
      P : typ Y → Type
      P y = g y ≡ g y
      path : (λ _ → EM A n) ≡ P
      path = funExt λ y → cong typ (EM≃ΩEM+1∙ n ∙ cong Ω (isHomogeneousEM (suc n) (g y)))
      start : Iso (g ≡ g) ((y : typ Y) → P y)
      start = iso funExt⁻ funExt (λ _ → refl) (λ _ → refl)
      end : Iso ((x : typ X) → P (fst f x)) (R g ≡ R g)
      end = iso funExt funExt⁻ (λ _ → refl) (λ _ → refl)

  abstract
    embed : Test f (EM∙ A n) → Connected (Y →∙ Z) → isEmbedding R
    equiv-proof (embed e c g h) p = T.rec isPropIsContr
      (λ q → equiv-proof (subst (λ z → isEquiv (cong {x = g} {y = z} R)) q (up e g)) p)
      (Iso.fun ST.PathIdTrunc₀Iso (isContr→isProp
        (isOfHLevelRespectEquiv 0 (invEquiv (fst (coHom≅coHomRed n A Y))) c)
        ST.∣ g ∣₂ ST.∣ h ∣₂))

module _ {X Y : Pointed₀} where
  private
    pointed : (f : X →∙ Y) (Z : Pointed₀) → isEmbedding (pull (fst f) (typ Z)) →
      isEmbedding (λ (a : Y →∙ Z) → a ∘∙ f)
    pointed (f , p) Z h = J (λ y q → isEmbedding (λ (a : (typ Y , y) →∙ Z) →
      _∘∙_ {A = X} a (f , q)))
      (subst isEmbedding (funExt λ a → ΣPathP (refl , lUnit (snd a)))
        (based-embedding (pt X) f Z h)) p

  abstract
    advance : (f : X →∙ Y) (A : AbGroup ℓ-zero) (n : ℕ) → Test f (EM∙ A n)
      → Connected (Y →∙ EM∙ A (suc n)) → Connected (X →∙ EM∙ A (suc n))
      → Test f (EM∙ A (suc n))
    advance f A n t c d = isEmbedding×isSurjection→isEquiv
      (pointed f _ (For.embed f A n t c) , λ a → T.map (λ p → const∙ _ _ , p)
        (Iso.fun ST.PathIdTrunc₀Iso (isContr→isProp d ST.∣ const∙ Y _ ∘∙ f ∣₂ ST.∣ a ∣₂)))
