{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module MixedProjectiveMapTensor where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.HLevels
open import Cubical.ZCohomology.Base
open import Cubical.ZCohomology.GroupStructure
open import Cubical.ZCohomology.Properties using (isConnectedKn)
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.WedgeConnectivity using (module WedgeConnectivity)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isConnectedEM)
open import Cubical.Algebra.AbGroup.Instances.Int using (ℤAbGroup)
import Cubical.Homotopy.EilenbergMacLane.GroupStructure as EM
import Cubical.HITs.PropositionalTruncation as PT
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.Truncation as T
open import TorusSmallRestriction using (BT)

sum : typ BT → typ BT → typ BT
sum = EM._+ₖ_ {G = ℤAbGroup} {n = 2}

private
  conn = isConnectedEM {G' = ℤAbGroup} 2
  plus : coHomK 2 → coHomK 2 → coHomK 2
  plus x y = x +[ 2 ]ₖ y

  additivity : (f : typ BT → coHomK 2) → PT.∥ ((a b : typ BT) → f (sum a b) ≡ plus (f a) (f b)) ∥₁
  additivity f = T.rec PT.squash₁ pointed
    (fst (isConnectedPath 1 (isConnectedSubtr 2 1 (isConnectedKn 1)) (f (pt BT)) (coHom-pt 2)))
    where
    pointed : f (pt BT) ≡ coHom-pt 2 → _
    pointed base = T.rec PT.squash₁ (λ coherence → PT.∣ WedgeConnectivity.extension 2 2
      BT conn BT conn P right left coherence ∣₁)
      (fst (isConnectedPath 1 (isConnectedPath 2 (isConnectedKn 1) _ _) (right (pt BT)) (left (pt BT))))
      where
      P : typ BT → typ BT → TypeOfHLevel ℓ-zero 4
      P a b = (f (sum a b) ≡ plus (f a) (f b)) ,
        isOfHLevelPath 4 (T.isOfHLevelTrunc 4) _ _
      right : (a : typ BT) → fst (P a (pt BT))
      right a = cong f (EM.rUnitₖ {G = ℤAbGroup} 2 a)
        ∙ sym (rUnitₖ 2 (f a)) ∙ cong (plus (f a)) (sym base)
      left : (b : typ BT) → fst (P (pt BT) b)
      left b = cong f (EM.lUnitₖ {G = ℤAbGroup} 2 b)
        ∙ sym (lUnitₖ 2 (f b)) ∙ cong (λ z → plus z (f b)) (sym base)

tensor-additive : ∀ {ℓ} {X : Type ℓ} (a b : X → typ BT) (c : coHom 2 (typ BT)) →
  coHomFun 2 (λ x → sum (a x) (b x)) c ≡ coHomFun 2 a c +[ 2 ]ₕ coHomFun 2 b c
tensor-additive a b = ST.elim (λ _ → ST.isSetPathImplicit) λ f →
  PT.rec (ST.squash₂ _ _) (λ e → cong ST.∣_∣₂ (funExt λ x → e (a x) (b x))) (additivity f)
