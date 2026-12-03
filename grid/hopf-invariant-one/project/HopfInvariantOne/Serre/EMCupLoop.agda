{-# OPTIONS --safe --cubical #-}
module HopfInvariantOne.Serre.EMCupLoop where

-- Full pointed compatibility of the actual raw cup product with the
-- actual EM delooping, in the positive degrees used by finite Serre
-- precision. The right side is obtained by actually looping the first
-- variable of a normalized curried cup map, not by assuming stability.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.GroupoidLaws using (rUnit; cong-∙∙)
open import Cubical.Data.Nat
open import Cubical.Data.Sigma using (ΣPathP)
open import Cubical.Algebra.Ring
open import Cubical.HITs.SmashProduct.Base using (_⋀∙_; ⋀→∙Homogeneous≡)
open import Cubical.Homotopy.Loopspace using (Ω; Ω→; ΩfunExtIso)
open import Cubical.Homotopy.EilenbergMacLane.Base
open import Cubical.Homotopy.EilenbergMacLane.Properties
  using (EM→ΩEM+1; EM→ΩEM+1-0ₖ; isHomogeneousEM)
import Cubical.Homotopy.EilenbergMacLane.CupProduct as Cup
import HopfInvariantOne.Serre.MappingCupPairing as MappingCup
import HopfInvariantOne.Geometry.SmashMapping as Smash
import HopfInvariantOne.Geometry.SmashNaturality as Natural
open PlusBis

loop-evaluation : {ℓA ℓB : Level} (A : Pointed ℓA) (B : Pointed ℓB)
  → Ω (A →∙ B ∙) →∙ (A →∙ Ω B ∙)
loop-evaluation A B = Iso.fun (ΩfunExtIso A B) , refl

module Construction {ℓX ℓR : Level} (X : Type ℓX) (R : Ring ℓR) where
  G = Ring→AbGroup R

  Mapping : ℕ → Pointed (ℓ-max ℓX ℓR)
  Mapping n = (X → EM G n) , (λ _ → 0ₖ n)

  -- Keep the pinned right-zero path. At a zero first input its only
  -- extra concatenation is removed by the explicit unit square, whose
  -- underlying function is constant in the basepoint parameter.
  positive-curried : (n m : ℕ)
    → Mapping (suc n) →∙ (Mapping (suc m) →∙ Mapping (suc n +' suc m) ∙)
  positive-curried n m .fst f .fst g x = Cup._⌣ₖ_ {G'' = R} {n = suc n} {m = suc m} (f x) (g x)
  positive-curried n m .fst f .snd i x = Cup.⌣ₖ-0ₖ {G'' = R} (suc n) (suc m) (f x) i
  positive-curried zero m .snd = ΣPathP (refl , sym (rUnit refl))
  positive-curried (suc n) m .snd = ΣPathP (refl , sym (rUnit refl))

  positive-pairing : (n m : ℕ)
    → (Mapping (suc n) ⋀∙ Mapping (suc m)) →∙ Mapping (suc n +' suc m)
  positive-pairing n m = Smash.uncurry (positive-curried n m)

  positive-pairing-agrees : (n m : ℕ)
    → positive-pairing n m ≡ MappingCup.Construction.pairing X R (suc n) (suc m)
  positive-pairing-agrees n m = ⋀→∙Homogeneous≡
    (isHomogeneousPi λ _ → isHomogeneousEM (suc n +' suc m)) (λ f g → funExt λ x → refl)

  delooping : (n : ℕ) → Mapping n →∙ Ω (Mapping (suc n))
  delooping n .fst f i x = EM→ΩEM+1 {G = G} n (f x) i
  delooping n .snd j i x = EM→ΩEM+1-0ₖ {G = G} n j i

  left-curried : (n m : ℕ)
    → Mapping (suc n) →∙ (Mapping (suc m) →∙ Ω (Mapping (suc (suc n +' suc m))) ∙)
  left-curried n m = post∘∙ (Mapping (suc m)) (delooping (suc n +' suc m))
    ∘∙ positive-curried n m

  right-curried : (n m : ℕ)
    → Mapping (suc n) →∙ (Mapping (suc m) →∙ Ω (Mapping (suc (suc n +' suc m))) ∙)
  right-curried n m = loop-evaluation (Mapping (suc m)) (Mapping (suc (suc n +' suc m)))
    ∘∙ (Ω→ (positive-curried (suc n) m) ∘∙ delooping (suc n))

  right-computation : (n m : ℕ) (f : typ (Mapping (suc n))) (g : typ (Mapping (suc m)))
    → right-curried n m .fst f .fst g
      ≡ (λ i x → Cup._⌣ₖ_ {G'' = R} {n = suc (suc n)} {m = suc m}
          (EM→ΩEM+1 {G = G} (suc n) (f x) i) (g x))
  right-computation n m f g =
    cong-∙∙ (λ h → h .fst g)
      (sym (positive-curried (suc n) m .snd))
      (cong (positive-curried (suc n) m .fst) (delooping (suc n) .fst f))
      (positive-curried (suc n) m .snd)
    ∙ sym (rUnit
      (λ i x → Cup._⌣ₖ_ {G'' = R} {n = suc (suc n)} {m = suc m}
        (EM→ΩEM+1 {G = G} (suc n) (f x) i) (g x)))

  raw-cup-loop : (n m : ℕ) (f : typ (Mapping (suc n))) (g : typ (Mapping (suc m)))
    → left-curried n m .fst f .fst g ≡ right-curried n m .fst f .fst g
  raw-cup-loop n m f g = (λ j i x → Cup.EM→ΩEM+1-distr⌣ₖ {G'' = R} n m (f x) (g x) j i)
    ∙ sym (right-computation n m f g)

  curried-stability : (n m : ℕ) → left-curried n m ≡ right-curried n m
  curried-stability n m = →∙Homogeneous≡ (isHomogeneous→∙ (isHomogeneousPath _ refl))
    (funExt λ f → →∙Homogeneous≡ (isHomogeneousPath _ refl) (funExt (raw-cup-loop n m f)))

  smash-stability : (n m : ℕ)
    → delooping (suc n +' suc m) ∘∙ positive-pairing n m
      ≡ Smash.uncurry (right-curried n m)
  smash-stability n m = Natural.uncurry-postcompose (delooping (suc n +' suc m))
    (positive-curried n m) ∙ cong Smash.uncurry (curried-stability n m)

  actual-stability : (n m : ℕ)
    → delooping (suc n +' suc m) ∘∙ MappingCup.Construction.pairing X R (suc n) (suc m)
      ≡ Smash.uncurry (right-curried n m)
  actual-stability n m = cong (delooping (suc n +' suc m) ∘∙_)
    (sym (positive-pairing-agrees n m)) ∙ smash-stability n m
