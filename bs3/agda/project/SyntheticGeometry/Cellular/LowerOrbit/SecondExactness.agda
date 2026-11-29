{-# OPTIONS --safe --cubical --guardedness #-}

module SyntheticGeometry.Cellular.LowerOrbit.SecondExactness where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Pointed
open import Cubical.Data.Sigma
open import Cubical.Algebra.AbGroup.Base using (AbGroup)
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM; EM∙; 0ₖ)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (EM≃ΩEM+1; isConnectedEM)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as PT
import Cubical.HITs.Pushout.Base as P
import SyntheticGeometry.Cellular.HomotopyDimension as D
import SyntheticGeometry.Cellular.MayerVietorisNull as MV
import SyntheticGeometry.Cellular.LowerOrbit.Classes as C
import SyntheticGeometry.Cellular.LowerOrbit.MatchingCocycles as M
open C using (Classes; pull; zero; represented; class-path; transport-null)

private
  variable
    ℓJ ℓU ℓV ℓL ℓT ℓZ : Level

module Diagram {J : Type ℓJ} {U : Type ℓU} {V : Type ℓV}
  {L : Type ℓL} {T : Type ℓT} (u : J → U) (v : J → V)
  (l : P.Pushout u v → L) (r : P.Pushout u v → T) where

  E = P.Pushout u v

  Compatible : Type ℓZ → Type (ℓ-max ℓJ (ℓ-max ℓU (ℓ-max ℓV ℓZ)))
  Compatible Y = Σ[ p ∈ (Classes U Y × Classes V Y) ]
    pull u (fst p) ≡ pull v (snd p)

  compatible-set : (Y : Type ℓZ) → isSet (Compatible Y)
  compatible-set Y = isSetΣ (isSet× ST.squash₂ ST.squash₂)
    (λ p → isProp→isSet (ST.squash₂ _ _))

  restrict-class : {Y : Type ℓZ} → Classes E Y → Compatible Y
  restrict-class {Y = Y} = ST.rec (compatible-set Y)
    (λ f → (ST.∣ (λ x → f (P.inl x)) ∣₂ , ST.∣ (λ y → f (P.inr y)) ∣₂)
      , cong ST.∣_∣₂ (funExt (λ j → cong f (P.push j))))

  difference : (Z : Pointed ℓZ)
    → Classes L (typ (Ω Z)) × Classes T (typ (Ω Z)) → Classes E (typ (Ω Z))
  difference Z p = ST.rec2 ST.squash₂
    (λ f g → ST.∣ (λ e → sym (f (l e)) ∙ g (r e)) ∣₂) (fst p) (snd p)

  restriction : (Z : Pointed ℓZ)
    → Classes L (typ (Ω Z)) × Classes T (typ (Ω Z)) → Compatible (typ (Ω Z))
  restriction Z p = restrict-class (difference Z p)

  ExactAt : (Z : Pointed ℓZ)
    → Type (ℓ-max ℓJ (ℓ-max ℓU (ℓ-max ℓV (ℓ-max ℓL (ℓ-max ℓT ℓZ)))))
  ExactAt Z = isEquiv (restriction Z)

  kernel : (Z : Pointed ℓZ) → ExactAt Z → C.Diagram.ClassKernel u v l r (Ω Z)
  kernel Z exactness = ST.elim2
    (λ a b → isSetΠ (λ _ → isSetΠ (λ _ → isProp→isSet
      (isProp× (ST.squash₂ a (zero (Ω Z))) (ST.squash₂ b (zero (Ω Z)))))))
    on-representatives
    where
    chart : (Classes L (typ (Ω Z)) × Classes T (typ (Ω Z))) ≃ Compatible (typ (Ω Z))
    chart = restriction Z , exactness

    on-representatives : (f : L → typ (Ω Z)) (g : T → typ (Ω Z))
      → ST.∣ (λ x → f (l (P.inl x))) ∣₂ ≡ ST.∣ (λ x → g (r (P.inl x))) ∣₂
      → ST.∣ (λ y → f (l (P.inr y))) ∣₂ ≡ ST.∣ (λ y → g (r (P.inr y))) ∣₂
      → (ST.∣ f ∣₂ ≡ zero (Ω Z)) × (ST.∣ g ∣₂ ≡ zero (Ω Z))
    on-representatives f g hU hV = PT.rec
      (isProp× (ST.squash₂ _ _) (ST.squash₂ _ _))
      (λ p → PT.rec (isProp× (ST.squash₂ _ _) (ST.squash₂ _ _))
        (finish p) (class-path hV)) (class-path hU)
      where
      finish : ((λ x → f (l (P.inl x))) ≡ (λ x → g (r (P.inl x))))
        → ((λ y → f (l (P.inr y))) ≡ (λ y → g (r (P.inr y))))
        → (ST.∣ f ∣₂ ≡ zero (Ω Z)) × (ST.∣ g ∣₂ ≡ zero (Ω Z))
      finish p q = cong fst equal , cong snd equal
        where
        values : fst chart (ST.∣ f ∣₂ , ST.∣ g ∣₂)
          ≡ fst chart (zero (Ω Z) , zero (Ω Z))
        values = Σ≡Prop (λ _ → ST.squash₂ _ _)
          (λ i → cong ST.∣_∣₂ (funExt (λ x →
            cong (λ z → sym z ∙ g (r (P.inl x))) (cong (λ h → h x) p)
              ∙ lCancel (g (r (P.inl x))) ∙ sym (lCancel refl))) i
            , cong ST.∣_∣₂ (funExt (λ y →
            cong (λ z → sym z ∙ g (r (P.inr y))) (cong (λ h → h y) q)
              ∙ lCancel (g (r (P.inr y))) ∙ sym (lCancel refl))) i)
        equal : (ST.∣ f ∣₂ , ST.∣ g ∣₂) ≡ (zero (Ω Z) , zero (Ω Z))
        equal = sym (retEq chart _) ∙ cong (invEq chart) values ∙ retEq chart _

  Fixup : (Z : Pointed ℓZ) → Type (ℓ-max ℓJ (ℓ-max ℓV ℓZ))
  Fixup Z = (k : J → typ (Ω (Ω Z)))
    → PT.∥ (Σ[ h ∈ (V → typ (Ω (Ω Z))) ] ((j : J) → h (v j) ≡ k j)) ∥₁

  Splitting : (Z : Pointed ℓZ) (k : E → typ (Ω Z))
    → Type (ℓ-max ℓJ (ℓ-max ℓU (ℓ-max ℓV (ℓ-max ℓL (ℓ-max ℓT ℓZ)))))
  Splitting Z k = Σ[ s ∈ (L → typ (Ω Z)) ] Σ[ g ∈ (T → typ (Ω Z)) ]
    ((e : E) → k e ≡ sym (s (l e)) ∙ g (r e))

  onto : (Z : Pointed ℓZ) → ExactAt Z → Fixup Z
    → (k : E → typ (Ω Z)) → PT.∥ Splitting Z k ∥₁
  onto Z exactness fixup k = PT.rec PT.squash₁
    (λ (f , hf) → PT.rec PT.squash₁
      (λ (g , hg) → choose f hf g hg) (represented (snd p)))
    (represented (fst p))
    where
    chart = restriction Z , exactness
    initial = restrict-class ST.∣ k ∣₂
    p = invEq chart initial

    choose : (f : L → typ (Ω Z)) → fst p ≡ ST.∣ f ∣₂
      → (g : T → typ (Ω Z)) → snd p ≡ ST.∣ g ∣₂ → PT.∥ Splitting Z k ∥₁
    choose f hf g hg = PT.rec PT.squash₁
      (λ a → PT.rec PT.squash₁ (λ b → PT.map
        (λ h → f , g , λ e → cong (λ t → t e) h)
        (M.OnPushout.comparison u v Z k target
          (λ x → sym (cong (λ t → t x) a))
          (λ y → sym (cong (λ t → t y) b)) fixup))
        (class-path (cong (λ c → snd (fst c)) agreement)))
      (class-path (cong (λ c → fst (fst c)) agreement))
      where
      target : E → typ (Ω Z)
      target e = sym (f (l e)) ∙ g (r e)
      pair-path : p ≡ (ST.∣ f ∣₂ , ST.∣ g ∣₂)
      pair-path i = hf i , hg i
      agreement : restriction Z (ST.∣ f ∣₂ , ST.∣ g ∣₂) ≡ initial
      agreement = sym (cong (restriction Z) pair-path) ∙ secEq chart initial

  null-second : (base : E) (G : AbGroup ℓZ)
    → ExactAt (EM∙ G 3) → MV.Tests.NullRestrictions l r base (EM G 2)
  null-second base G exactness = transport-null l r base (EM≃ΩEM+1 {G = G} 2)
    (C.Diagram.null-legs u v l r base (Ω (EM∙ G 3)) (kernel (EM∙ G 3) exactness))

  third-difference : (base : E) (G : AbGroup ℓZ)
    → ExactAt (EM∙ G 3) → Fixup (EM∙ G 3)
    → MV.Tests.LoopRestrictionsSurject l r base (EM G 3)
  third-difference base G exactness fixup z = PT.rec (isPropΠ (λ _ → PT.squash₁))
    (λ p → subst Split p (onto (EM∙ G 3) exactness fixup))
    (D.inhabited (isConnectedPath 1
      (isConnectedSubtr 2 2 (isConnectedEM {G' = G} 3)) (0ₖ {G = G} 3) z))
    where
    Split : EM G 3 → Type _
    Split z = (k : E → z ≡ z) → PT.∥ Splitting (EM G 3 , z) k ∥₁
