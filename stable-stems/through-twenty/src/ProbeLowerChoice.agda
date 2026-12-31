{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ProbeLowerChoice where

-- After fixing the relative component, the correction that makes
-- the comparison tame gives a second well-defined relative component.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Bool using (Bool; false; true)
open import Cubical.HITs.SetTruncation using (∣_∣₂)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)

private module ProbeLowerDirection where
  -- The correction above U⁺ depends only on the restriction to W′.
  -- This also removes the base point choices in the three coordinates.
  open import Cubical.Foundations.Pointed.Homogeneous using (→∙Homogeneous≡)
  open import Cubical.Homotopy.EilenbergMacLane.Properties using (isHomogeneousEM)
  open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
  open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomHom∙; _+ₕ∙_)
  open import HopfInvariantOne.Algebra.AugmentedTensorContraction using (Scalars)
  open import HopfInvariantOne.Geometry.SteenrodConnecting using (Sq⁺∙; SqRed⁺)
  open import AdamsTerms using (H; module At)
  open IsGroupHom

  open import ProbeRotationColumns using (M; entry)
  open import ProbeWideMark using (W; character; kills)
  open import ProbeProjectiveRestriction using (W′; restrict; kernel)
  open import PointwiseProbeNull using (module P)
  open import TowerProbe using (v; x)
  open import BinaryCohomologyCorrection using (choose)
  import ProbeRotationAdjustment
  import ProbeRotationUpstairs
  import HopfInvariantOne.Geometry.CofiberCohomologyExact as Exact
  open P using (U⁺; project)

  module A = ProbeRotationAdjustment.Over W character kills using (t₂; t₃; t₄)
  open ProbeRotationUpstairs.On public using (direction)
  private
    module B = AbGroupStr (snd Scalars)
    module F = Exact.Functor ℤ/2 59
    boundary = coHomHom∙ {G = ℤ/2} 59 restrict
    abstract
      twice : (x : Bool) → x B.+ x ≡ false
      twice false = refl
      twice true = refl

      drop : (u w : fst (H W 59)) → fst boundary u ≡ fst boundary w → fst character u ≡ fst character w
      drop u w e = sym (B.+IdR _) ∙ cong (fst character u B.+_) (sym (twice (fst character w)))
        ∙ B.+Assoc _ _ _ ∙ cong (B._+ fst character w) bit ∙ B.+IdL _
        where
        bit : fst character u B.+ fst character w ≡ false
        bit = sym (pres· (snd character) u w) ∙ kernel (u +ₕ∙ w)
          (pres· (snd boundary) u w ∙ cong (_+ₕ∙ fst boundary w) e ∙ At.red-two W′ 59 _)

    a = Sq⁺∙ 51 1 ∘∙ (v ∘∙ project)
    b = Sq⁺∙ 51 2 ∘∙ (x ∘∙ project)
    d = Sq⁺∙ 52 2 ∘∙ a
    form : Bool → Bool → Bool → U⁺ →∙ M
    fst (form i j k) u = fst (choose 52 i a) u , fst (choose 53 j b) u , fst (choose 54 k d) u
    snd (form i j k) t = snd (choose 52 i a) t , snd (choose 53 j b) t , snd (choose 54 k d) t

    module At-input (u : W →∙ M) where
      i = fst A.t₂ ∣ entry 2 ∘∙ u ∣₂
      j = fst A.t₃ ∣ entry 3 ∘∙ u ∣₂
      k = fst A.t₄ ∣ entry 4 ∘∙ u ∣₂
  abstract
    same : (u w : W →∙ M) → ((y : typ W′) → fst u (fst restrict y) ≡ fst w (fst restrict y)) →
      direction u ≡ direction w
    same u w h t = form (α t) (β t) (γ t)
      where
      module V = At-input u
      module Z = At-input w
      α : V.i ≡ Z.i
      α = drop (SqRed⁺ 54 5 (SqRed⁺ 52 2 ∣ entry 2 ∘∙ u ∣₂)) (SqRed⁺ 54 5 (SqRed⁺ 52 2 ∣ entry 2 ∘∙ w ∣₂))
        (cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM {G = ℤ/2} 59) (funExt λ y →
          cong (fst (Sq⁺∙ 54 5 ∘∙ (Sq⁺∙ 52 2 ∘∙ entry 2))) (h y))))
      β : V.j ≡ Z.j
      β = drop (SqRed⁺ 53 6 ∣ entry 3 ∘∙ u ∣₂) (SqRed⁺ 53 6 ∣ entry 3 ∘∙ w ∣₂)
        (cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM {G = ℤ/2} 59) (funExt λ y →
          cong (fst (Sq⁺∙ 53 6 ∘∙ entry 3)) (h y))))
      γ : V.k ≡ Z.k
      γ = drop (SqRed⁺ 54 5 ∣ entry 4 ∘∙ u ∣₂) (SqRed⁺ 54 5 ∣ entry 4 ∘∙ w ∣₂)
        (cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM {G = ℤ/2} 59) (funExt λ y →
          cong (fst (Sq⁺∙ 54 5 ∘∙ entry 4)) (h y))))

open import Cubical.Cohomology.EilenbergMacLane.Base using (0ₕ∙)
open import StableTower using (T₁₂)
import StableTimeline
open import ProbeWideMark using (W; to-U)
open import PointwiseProbeNull using (module P)
open import ProbeMatchRule using (Move)
open import ProbeProjectiveRestriction using (W′; restrict)
open import HopfInvariantOne.Geometry.SteenrodConnecting using (SqRed⁺)
import ProbeLowerTests as Low
import ProbeLowerMeasurements
import ProbeLowerComponent
import ProbeEarlyPair

import ProbeFrontCapture
open import ProbeRotationColumns using (M)
open ProbeLowerDirection using (direction)

module Over (tower : T₁₂) where
  open StableTimeline.Over tower using (X₃; o₃)
  open ProbeLowerMeasurements.Over tower using (Source; Comparison; compare; Input; Good; k; F;
    module Between; chosen)
  open ProbeLowerComponent.Over tower using (pair; base; post; same)
  open ProbeEarlyPair.Over tower using (Pair; turn)
  open ProbeFrontCapture.Over X₃ o₃ using (delta; move)

  read : Pair → typ W′ → typ M
  read (g , p) y = let w = fst restrict y in
    delta {x = fst (g (fst to-U w))} (move (p y) (chosen w)) (snd (g (fst to-U w)))
  at : Comparison → Input → typ W → typ M
  at p a = turn (base a) p
  Point : Comparison → Input → Type
  Point p a = at p a (pt W) ≡ pt M
  corrected : (p : Comparison) (a : Input) → Point p a → Pair
  corrected p a e = post (direction (at p a , e)) (pair p a)

  abstract
    invariant : (p q : Comparison) (v z : Input) (e : Point p v) (e′ : Point q z) →
      pair p v ≡ pair q z → corrected p v e ≡ corrected q z e′
    invariant p q v z e e′ path = cong₂ post
      (ProbeLowerDirection.same (at p v , e) (at q z , e′) (λ y → cong (λ h → read h y) path))
      path

    agree : (p q : Source) (v z : Input) → Good (compare p) v → Good (compare q) z →
      ((m : Move) → SqRed⁺ 53 2 (Between.δ₃ m v z) ≡ 0ₕ∙ 55) →
      (e : Point (compare p) v) (e′ : Point (compare q) z) →
      T.∥ corrected (compare p) v e ≡ corrected (compare q) z e′ ∥₁
    agree p q v z l r h e e′ = T.map (invariant (compare p) (compare q) v z e e′) (same p q v z l r h)
