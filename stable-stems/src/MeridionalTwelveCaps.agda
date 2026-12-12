{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module MeridionalTwelveCaps where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.GroupoidLaws using (lUnit; rUnit; assoc; symDistr)
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat.Base using (ℕ; zero; suc; _+_)
open import Cubical.HITs.Sn.Base using (S₊; S₊∙)
open import Cubical.HITs.Sn.Properties using (invSphere; invSphere²)
open import SpherePolarAntipode using (antipode₆-is-reflection)
open import Cubical.HITs.Susp.Base using (north; south; merid)
open import Cubical.Data.Sigma using (ΣPathP)
import Cubical.HITs.PropositionalTruncation as PT
import Cubical.HITs.SetTruncation as ST
open import Cubical.Foundations.Equiv using (_≃_; invEq; retEq; compEquiv; propBiimpl→Equiv)
open import Hopf.Homotopy.SphericalHopfFromTranslations using (positiveSpherePaths)
import MeridionalTwelve as M
import MeridionalFrameCaps as Caps

private
  S = S₊∙ 7
  N = pt S
  Loop = N ≡ N

  append-word : (k m : ℕ) (p : Loop)
    → M.word k p ∙ M.word m p ≡ M.word (k + m) p
  append-word zero m p = sym (lUnit (M.word m p))
  append-word (suc k) m p = sym (assoc p (M.word k p) (M.word m p))
    ∙ cong (p ∙_) (append-word k m p)

half full : S₊ 6 → Loop
half v = M.word 3 (M.excursion v)
full v = M.word 6 (M.excursion v)

private
  antipode-twice : (v : S₊ 6) → M.antipode₆ (M.antipode₆ v) ≡ v
  antipode-twice v = antipode₆-is-reflection (M.antipode₆ v)
    ∙ cong invSphere (antipode₆-is-reflection v) ∙ invSphere² 6 v

  excursion-reverses : (v : S₊ 6) → M.excursion (M.antipode₆ v) ≡ sym (M.excursion v)
  excursion-reverses v = cong (λ x → merid (M.antipode₆ v) ∙ sym (merid x)) (antipode-twice v)
    ∙ sym (symDistr (merid v) (sym (merid (M.antipode₆ v))))

  rotate-word : (k : ℕ) (p : Loop) → M.word k p ∙ p ≡ p ∙ M.word k p
  rotate-word zero p = sym (lUnit p) ∙ rUnit p
  rotate-word (suc k) p = sym (assoc p (M.word k p) p) ∙ cong (p ∙_) (rotate-word k p)

  reverse-word : (k : ℕ) (p : Loop) → M.word k (sym p) ≡ sym (M.word k p)
  reverse-word zero p = refl
  reverse-word (suc k) p = sym (rotate-word k (sym p))
    ∙ cong (_∙ sym p) (reverse-word k p) ∙ sym (symDistr p (M.word k p))

half-reverses : (v : S₊ 6) → half (M.antipode₆ v) ≡ sym (half v)
half-reverses v = cong (M.word 3) (excursion-reverses v) ∙ reverse-word 3 (M.excursion v)

module Construction {B : Pointed₀} (h f : S →∙ B) where
  module Two = Caps.Caps h f half half
  module G = Two.Glue full (λ v → append-word 3 3 (M.excursion v))

  first-is-twelve : G.first-map ≡ M.twelve
  first-is-twelve = ΣPathP (funExt (λ { north → refl ; south → refl ; (merid v i) → refl }) , refl)

  frame-over-twelve : Two.Seam → Two.C.Completion.FirstLift M.twelve
  frame-over-twelve s = G.frame s , G.first-law s ∙ first-is-twelve

  -- Take the degree-twelve meridian also as the motion of the second vector.
  -- This produces one concrete pair of path endpoints in the base B.
  ProjectedAgreement : Type₀
  ProjectedAgreement = (v : S₊ 6) →
    Two.anchor ∙ cong (fst f) (half v)
      ≡ cong (fst h) (full v) ∙ (Two.anchor ∙ cong (fst f) (sym (half v)))

  projected→seam : ProjectedAgreement → Two.Seam
  projected→seam = Two.projected-seam full

  open Two public using (pole; anchor; north-rim; south-rim; north-cap; south-cap; Seam)


  seam→lift : Seam → Two.C.FirstLES.PointedLift 12
  seam→lift s = PT.∣ G.frame s , G.first-law s ∙ first-is-twelve ∙ M.twelve-pinch ∣₁

  lift→seam : ((x : Two.C.SecondOver N) → PT.∥ x ≡ pole ∥₁)
    → Two.C.FirstLES.PointedLift 12 → PT.∥ Seam ∥₁
  lift→seam connected = PT.rec PT.squash₁ λ { (c , p) →
    G.lift→seam connected (c , p ∙ sym M.twelve-pinch ∙ sym first-is-twelve) }


  module SphereRims (chart : Two.C.SecondOver N ≃ S₊ 3) where
    north-sphere south-sphere : S₊ 6 → S₊ 3
    north-sphere v = fst chart (north-rim v)
    south-sphere v = fst chart (south-rim v)

    antipodal-rim : (v : S₊ 6) → north-sphere (M.antipode₆ v) ≡ south-sphere v
    antipodal-rim v = cong (λ p → fst chart (north , Two.anchor ∙ cong (fst f) p)) (half-reverses v)

    AntipodalAgreement : Type₀
    AntipodalAgreement = (v : S₊ 6) → north-sphere v ≡ north-sphere (M.antipode₆ v)

    SphereSeam : Type₀
    SphereSeam = (v : S₊ 6) → north-sphere v ≡ south-sphere v

    private
      back : (x y : Two.C.SecondOver N) → fst chart x ≡ fst chart y → x ≡ y
      back x y p = sym (retEq chart x) ∙ cong (invEq chart) p ∙ retEq chart y

    sphere→seam : SphereSeam → Seam
    sphere→seam s v = back (north-rim v) (south-rim v) (s v)

    lift→sphere : Two.C.FirstLES.PointedLift 12 → PT.∥ SphereSeam ∥₁
    lift→sphere frameLift = PT.map (λ s v → cong (fst chart) (s v)) (lift→seam connected frameLift)
      where
      connected : (x : Two.C.SecondOver N) → PT.∥ x ≡ pole ∥₁
      connected x = PT.map (back x pole) (positiveSpherePaths 2 (fst chart x) (fst chart pole))


    sphere-seam≃first-zero : PT.∥ SphereSeam ∥₁ ≃ Two.C.FirstLES.Zero 12
    sphere-seam≃first-zero = propBiimpl→Equiv PT.squash₁ (ST.squash₂ _ _)
      (PT.rec (ST.squash₂ _ _) λ s → Two.C.FirstLES.lift→zero 12 (seam→lift (sphere→seam s)))
      (λ z → lift→sphere (Two.C.FirstLES.zero→lift 12 z))

    antipodal≃sphere-seam : PT.∥ AntipodalAgreement ∥₁ ≃ PT.∥ SphereSeam ∥₁
    antipodal≃sphere-seam = propBiimpl→Equiv PT.squash₁ PT.squash₁
      (PT.map λ a v → a v ∙ antipodal-rim v)
      (PT.map λ s v → s v ∙ sym (antipodal-rim v))

    module Target (Z : Type₀) (comparison : Two.C.FirstLES.Zero 12 ≃ Z) where
      sphere-seam≃target : PT.∥ SphereSeam ∥₁ ≃ Z
      sphere-seam≃target = compEquiv sphere-seam≃first-zero comparison

      antipodal-agreement≃target : PT.∥ AntipodalAgreement ∥₁ ≃ Z
      antipodal-agreement≃target = compEquiv antipodal≃sphere-seam sphere-seam≃target
