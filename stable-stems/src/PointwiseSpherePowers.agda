{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module PointwiseSpherePowers where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Nat.Base using (ℕ; zero; suc)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_)
open import Cubical.Homotopy.Group.Base
open import Cubical.Homotopy.HSpace using (HSpace; LeftInvHSpace)
open import BoundaryLift using (pinchMultiple; pinchMultiple-class)

module Powers (X : Pointed₀) (n : ℕ) (H : HSpace X) (left : LeftInvHSpace H) where
  private
    S = S₊∙ (suc n)
    Maps = S →∙ X
    PairMaps = S →∙ (X ×∙ X)
    X₂ = X ×∙ X
    G = π'Gr n X
    hom = LeftInvHSpace.isHomogeneousHSp left

    eqX : {f g : Maps} → fst f ≡ fst g → f ≡ g
    eqX = →∙Homogeneous≡ hom

    pair : Maps → Maps → PairMaps
    fst (pair f g) s = fst f s , fst g s
    snd (pair f g) i = snd f i , snd g i

    pr₁ pr₂ : X₂ →∙ X
    pr₁ = fst , refl
    pr₂ = snd , refl

    separate : (u v : PairMaps)
      → ST.∣ pr₁ ∘∙ u ∣₂ ≡ ST.∣ pr₁ ∘∙ v ∣₂
      → ST.∣ pr₂ ∘∙ u ∣₂ ≡ ST.∣ pr₂ ∘∙ v ∣₂
      → ST.∣ u ∣₂ ≡ ST.∣ v ∣₂
    separate u v p q = T.rec2 (ST.squash₂ ST.∣ u ∣₂ ST.∣ v ∣₂)
      (λ (t : pr₁ ∘∙ u ≡ pr₁ ∘∙ v) (s : pr₂ ∘∙ u ≡ pr₂ ∘∙ v)
        → cong ST.∣_∣₂ (→∙Homogeneous≡ {f∙ = u} {g∙ = v} (isHomogeneousProd hom hom)
        (λ i a → fst (t i) a , fst (s i) a)))
      (Iso.fun ST.PathIdTrunc₀Iso p) (Iso.fun ST.PathIdTrunc₀Iso q)

    op = ·π' n {A = X}

    pair-splits : (f g : Maps) → ST.∣ ∙Π (pair f 1Π) (pair 1Π g) ∣₂ ≡ ST.∣ pair f g ∣₂
    pair-splits f g = separate _ _ first second
      where
      u = pair f 1Π
      v = pair 1Π g
      first : ST.∣ pr₁ ∘∙ ∙Π u v ∣₂ ≡ ST.∣ pr₁ ∘∙ pair f g ∣₂
      first = IsGroupHom.pres· (snd (π'∘∙Hom n pr₁)) ST.∣ u ∣₂ ST.∣ v ∣₂
        ∙ cong₂ op (cong ST.∣_∣₂ (eqX {f = pr₁ ∘∙ u} {g = f} refl))
                   (cong ST.∣_∣₂ (eqX {f = pr₁ ∘∙ v} {g = 1Π} refl))
        ∙ π'-rUnit n ST.∣ f ∣₂ ∙ cong ST.∣_∣₂ (eqX refl)
      second : ST.∣ pr₂ ∘∙ ∙Π u v ∣₂ ≡ ST.∣ pr₂ ∘∙ pair f g ∣₂
      second = IsGroupHom.pres· (snd (π'∘∙Hom n pr₂)) ST.∣ u ∣₂ ST.∣ v ∣₂
        ∙ cong₂ op (cong ST.∣_∣₂ (eqX {f = pr₂ ∘∙ u} {g = 1Π} refl))
                   (cong ST.∣_∣₂ (eqX {f = pr₂ ∘∙ v} {g = g} refl))
        ∙ π'-lUnit n ST.∣ g ∣₂ ∙ cong ST.∣_∣₂ (eqX refl)

    mul : X₂ →∙ X
    fst mul (a , b) = HSpace.μ H a b
    snd mul = HSpace.μₗ H (pt X)

  pointwise : Maps → Maps → Maps
  pointwise f g = mul ∘∙ pair f g

  pointwise-class : (f g : Maps) → ST.∣ pointwise f g ∣₂ ≡ op ST.∣ f ∣₂ ST.∣ g ∣₂
  pointwise-class f g = cong (fst (π'∘∙Hom n mul)) (sym (pair-splits f g))
    ∙ IsGroupHom.pres· (snd (π'∘∙Hom n mul)) ST.∣ pair f 1Π ∣₂ ST.∣ pair 1Π g ∣₂
    ∙ cong₂ op (cong ST.∣_∣₂ (eqX (funExt λ s → HSpace.μᵣ H (fst f s))))
               (cong ST.∣_∣₂ (eqX (funExt λ s → HSpace.μₗ H (fst g s))))

  pointwisePower : ℕ → Maps → Maps
  pointwisePower zero f = 1Π
  pointwisePower (suc k) f = pointwise f (pointwisePower k f)

  pointwisePower-class : (k : ℕ) (f : Maps)
    → ST.∣ pointwisePower k f ∣₂ ≡ (pos k ℤ[ G ]· ST.∣ f ∣₂)
  pointwisePower-class zero f = refl
  pointwisePower-class (suc k) f = pointwise-class f _
    ∙ cong (op ST.∣ f ∣₂) (pointwisePower-class k f)

  pointwise→pinch-null : (k : ℕ) (f : Maps)
    → T.∥ pointwisePower k f ≡ const∙ S X ∥₁
    → T.∥ pinchMultiple k f ≡ const∙ S X ∥₁
  pointwise→pinch-null k f p = Iso.fun ST.PathIdTrunc₀Iso
    (sym (pinchMultiple-class n k f) ∙ sym (pointwisePower-class k f)
      ∙ Iso.inv ST.PathIdTrunc₀Iso p)

  -- Homogeneity turns an ordinary nullhomotopy into a pointed one.
  OrdinaryNull : ℕ → Maps → Type₀
  OrdinaryNull k f = T.∥ ((s : typ S) → fst (pointwisePower k f) s ≡ pt X) ∥₁

  ordinary→pinch-null : (k : ℕ) (f : Maps) → OrdinaryNull k f
    → T.∥ pinchMultiple k f ≡ const∙ S X ∥₁
  ordinary→pinch-null k f p = pointwise→pinch-null k f
    (T.map (λ h → eqX (funExt h)) p)

  pinch→ordinary-null : (k : ℕ) (f : Maps)
    → T.∥ pinchMultiple k f ≡ const∙ S X ∥₁ → OrdinaryNull k f
  pinch→ordinary-null k f p = T.map (λ q s i → fst (q i) s)
    (Iso.fun ST.PathIdTrunc₀Iso
      (pointwisePower-class k f ∙ pinchMultiple-class n k f ∙ Iso.inv ST.PathIdTrunc₀Iso p))

open import Hopf.Homotopy.SphericalHopfFromTranslations using (positiveSpherePaths)
import Hopf.Homotopy.ConnectedHSpaceHopf as Connected

module SpherePowers (H : HSpace (S₊∙ 3)) where
  private
    module U = Connected.Unital (S₊∙ 3) (HSpace.μ H) (HSpace.μₗ H) (HSpace.μᵣ H)
      (positiveSpherePaths 2)
    left : LeftInvHSpace H
    LeftInvHSpace.μ-equiv left = U.isEquiv-μ'

  open Powers (S₊∙ 3) 5 H left public
