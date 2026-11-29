{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SyntheticGeometry.BS3.LowerGeometry.PolarCharacterLaws where

-- Literal fundamental-group statements for actual polar maps.  Sign
-- connectedness gives surjectivity, and a chosen sign kills all loops.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Equiv.Properties
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.HLevels
open import Cubical.Data.Sigma
import Cubical.HITs.PropositionalTruncation as PT
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.Truncation as Tr
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.Group.Base using (πGr)
open import Cubical.Algebra.Group.Base
open import SyntheticGeometry.BS3.TorsorFundamentalGroup using (group-action-on-paths)
open import SyntheticGeometry.BS3.ProjectivePlane using (TwoPointSets)
open import SyntheticGeometry.BS3.Polar.Base
open import SyntheticGeometry.BS3.Polar.SignDetection
open import SyntheticGeometry.BS3.Polar.PlaneCofiber using (Marked; marked-contractible)

private
  polar-equal : (w : polar-frame-total) (p q : w ≡ w)
    → cong polar-forget-signs p ≡ cong polar-forget-signs q → ST.∣ p ∣₂ ≡ ST.∣ q ∣₂
  polar-equal w p q same = cong (Iso.inv Tr.setTruncTrunc2Iso) (polar-loop-equality w p q same)

onto-from-labels : {ℓ : Level} {A : Type ℓ} (u : A → polar-frame-total)
  → isConnectedFun 2 (polar-forget-signs ∘ u) → (a : A)
  → (g : πGr 0 (polar-frame-total , u a) .fst)
  → PT.∥ fiber (group-action-on-paths u a .fst) g ∥₁
onto-from-labels u connected a = ST.elim (λ _ → isProp→isSet PT.squash₁)
  (λ p → PT.map (λ { (q , same) → ST.∣ q ∣₂ , polar-equal (u a) (cong u q) p same })
    (isConnectedSuc→isSurjection (isConnectedCong 1 (polar-forget-signs ∘ u) connected)
      (cong polar-forget-signs p)))

labels-null : {ℓ : Level} {A : Type ℓ} (f : A → TwoPointSets)
  → ((a : A) → f a .fst) → (a : A) (p : a ≡ a) → cong f p ≡ refl
labels-null f choose a p = cong (cong fst)
  (isContr→isOfHLevel 2 marked-contractible
    (f a , choose a) (f a , choose a) (cong (λ x → f x , choose x) p) refl)

kills-from-labels : {ℓ : Level} {A : Type ℓ} (u : A → polar-frame-total)
  → ((a : A) → polar-forget-signs (u a) .fst) → (a : A)
  → (g : πGr 0 (A , a) .fst)
  → group-action-on-paths u a .fst g ≡ GroupStr.1g (πGr 0 (polar-frame-total , u a) .snd)
kills-from-labels u choose a = ST.elim (λ _ → isProp→isSet (ST.squash₂ _ _))
  (λ p → polar-equal (u a) (cong u p) refl (labels-null (polar-forget-signs ∘ u) choose a p))

post-onto : {ℓA ℓP ℓT : Level} {A : Type ℓA} {P : Type ℓP} {T : Type ℓT}
  (u : A → P) (e : P ≃ T) (a : A)
  → ((g : πGr 0 (P , u a) .fst) → PT.∥ fiber (group-action-on-paths u a .fst) g ∥₁)
  → (g : πGr 0 (T , e .fst (u a)) .fst)
  → PT.∥ fiber (group-action-on-paths (e .fst ∘ u) a .fst) g ∥₁
post-onto u e a onto g = PT.map (λ { (s , p) → s , triangle s
  ∙ cong (Iso.fun pi-iso) p ∙ Iso.sec pi-iso g }) (onto (Iso.inv pi-iso g))
  where
  pi-iso = ST.setTruncIso (equivToIso (congEquiv e))
  triangle : (s : πGr 0 (_ , a) .fst)
    → group-action-on-paths (e .fst ∘ u) a .fst s
      ≡ Iso.fun pi-iso (group-action-on-paths u a .fst s)
  triangle = ST.elim (λ _ → isProp→isSet (ST.squash₂ _ _)) (λ _ → refl)
