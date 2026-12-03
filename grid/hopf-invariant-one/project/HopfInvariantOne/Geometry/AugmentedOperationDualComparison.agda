{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.AugmentedOperationDualComparison where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Data.Nat.Order using (_≤_; ≤-trans; ≤SumLeft; suc-≤-suc; ≤-refl)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.Group.MorphismProperties using (makeIsGroupHom; compGroupHom; GroupHom≡)
open import Cubical.Algebra.Group.Subgroup using (kerGroup≡)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRed; coHomFun∙; coHomHom∙; coHomRedGr; 0ₕ∙)
open import HopfInvariantOne.Geometry.CupSuspensionEquivalence using (reduced-degree-map)
open import HopfInvariantOne.Geometry.SuspensionNormalization using (reduced-degree-map-natural)
open import HopfInvariantOne.Geometry.SteenrodConnecting using (SqRed⁺; SqRed⁺-natural)
import HopfInvariantOne.Geometry.SphereAugmentationPrimitive as P

module At {X Y Z : Pointed₀} (s : X →∙ Y) (t : X →∙ Z) (u : Y →∙ Z) (N : ℕ)
  (commutes : (d : ℕ) (x : coHomRed d ℤ/2 Z) → coHomFun∙ d s (coHomFun∙ d u x) ≡ coHomFun∙ d t x)
  (equiv : (d : ℕ) → d ≤ 2 + N → isEquiv (coHomFun∙ {G = ℤ/2} d u)) where
  module A = P.On s N
  module B = P.On t N
  private
    Q : (d : ℕ) → d ≤ 2 + N → coHomRed d ℤ/2 Z ≃ coHomRed d ℤ/2 Y
    Q d b = coHomFun∙ d u , equiv d b
    R = Q (2 + N) ≤-refl
    tr : B.Tests → A.Tests
    tr (d , i , p , x , z) = d , i , p , coHomFun∙ (suc d) u x , commutes (suc d) x ∙ z
    test : ∀ v → coHomFun∙ (2 + N) u (B.composite v) ≡ A.composite (tr v)
    test (d , i , p , x , z) = reduced-degree-map-natural (cong suc p) u (SqRed⁺ (suc d) (suc i) x)
      ∙ cong (reduced-degree-map (cong suc p)) (SqRed⁺-natural (suc d) (suc i) u x)
  restrict : AbGroupHom A.Forms B.Forms
  restrict .fst a .fst = compGroupHom (coHomHom∙ (2 + N) u) (a .fst)
  restrict .fst a .snd = funExt λ v → cong (a .fst .fst) (test v) ∙ funExt⁻ (a .snd) (tr v)
  restrict .snd = makeIsGroupHom λ a b → kerGroup≡ B.tests (GroupHom≡ refl)
  private
    e : AbGroupEquiv (coHomRedGr (2 + N) ℤ/2 Z) (coHomRedGr (2 + N) ℤ/2 Y)
    e = R , coHomHom∙ (2 + N) u .snd
    module M where
      open import Cubical.Algebra.Group.MorphismProperties public using (GroupEquiv→GroupHom; invGroupEquiv)
    back : B.Forms .fst → A.Forms .fst
    back v .fst = compGroupHom (M.GroupEquiv→GroupHom (M.invGroupEquiv e)) (v .fst)
    back v .snd = funExt λ { (d , i , p , x , z) →
      let lo = Q (suc d) (suc-≤-suc (subst (d ≤_) p ≤SumLeft))
          a = invEq lo x
          y : B.Tests
          y = d , i , p , a , sym (commutes (suc d) a) ∙ cong (coHomFun∙ (suc d) s) (secEq lo x) ∙ z
          k = cong (λ r → reduced-degree-map (cong suc p) (SqRed⁺ (suc d) (suc i) r)) (sym (secEq lo x)) ∙ sym (test y)
      in cong (v .fst .fst) (cong (invEq R) k ∙ retEq R (B.composite y)) ∙ funExt⁻ (v .snd) y }
  equivalence : AbGroupEquiv A.Forms B.Forms
  equivalence .fst = isoToEquiv (iso (restrict .fst) back
    (λ v → kerGroup≡ B.tests (GroupHom≡ (funExt (λ x → cong (v .fst .fst) (retEq R x)))))
    (λ v → kerGroup≡ A.tests (GroupHom≡ (funExt (λ x → cong (v .fst .fst) (secEq R x))))))
  equivalence .snd = restrict .snd
