{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.ColoredJoinModTwoRadialChart where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous using (→∙Homogeneous≡)
open import Cubical.Foundations.HLevels using (isSetΠ; isProp→isSet)
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Data.Fin.Base using (fone)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤ/2-elim)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (makeIsGroupHom)
open import Cubical.Homotopy.EilenbergMacLane.Order2 using (+ₖ≡id-ℤ/2)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isHomogeneousEM)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHom; coHomGr; coHomFun; coHomHom; coHomRedGr; 0ₕ; 0ₕ∙)
import Cubical.HITs.SetTruncation as ST
import HopfInvariantOne.Geometry.ColoredJoinRadialAddition as Add

private
  module O = Add.Operation ℤ/2 0
  𝔽 = ℤ/2 .fst
  diag : 𝔽 → 𝔽 × 𝔽
  diag x = x , x
  values : (P : Type₀) → Iso (coHom 0 ℤ/2 P) (P → 𝔽)
  values P = ST.setTruncIdempotentIso (isSetΠ λ _ → AbGroupStr.is-set (ℤ/2 .snd))
  evaluate : {A B : Type₀} (f : A → B) (v : coHom 0 ℤ/2 B) (x : A)
    → Iso.fun (values B) v (f x) ≡ Iso.fun (values A) (coHomFun 0 f v) x
  evaluate f = ST.elim (λ _ → Cubical.Foundations.HLevels.isSetΠ λ x → isProp→isSet (AbGroupStr.is-set (ℤ/2 .snd) _ _))
    (λ _ x → refl)
  ext : (u v : coHom 0 ℤ/2 (𝔽 × 𝔽)) (l : 𝔽 → 𝔽 × 𝔽)
    (e : coHomFun 0 l u ≡ coHomFun 0 l v) (a : 𝔽)
    → Iso.fun (values _) u (l a) ≡ Iso.fun (values _) v (l a)
  ext u v l e a = evaluate l u a ∙ cong (λ z → Iso.fun (values _) z a) e ∙ sym (evaluate l v a)

module Zero (s : ℕ) where
  module A = Add.At ℤ/2 s 0
  module L = A.Law
  private
    module W = AbGroupStr (A.V 𝔽 .snd)
    module H = AbGroupStr (O.X 𝔽 .snd)
    double : (x : A.V 𝔽 .fst) → W._+_ x x ≡ W.0g
    double = ST.elim (λ _ → isProp→isSet (ST.squash₂ _ _)) λ f → cong ST.∣_∣₂
      (→∙Homogeneous≡ (isHomogeneousEM (s + 0)) (funExt λ p → +ₖ≡id-ℤ/2 (s + 0) (f .fst p)))
    identity : coHom 0 ℤ/2 𝔽
    identity = ST.∣ (λ x → x) ∣₂
    diagonal : coHomFun 0 diag L.class ≡ coHomFun 0 diag L.sum
    diagonal = L.natural-op diag O.pr O.qr ∙ cong (invEq (A.A.radial 𝔽))
      (double (A.A.radial 𝔽 .fst identity) ∙ sym (A.A.radial-zero 𝔽))
      ∙ retEq (A.A.radial 𝔽) (0ₕ 0) ∙ sym (cong ST.∣_∣₂ (funExt (+ₖ≡id-ℤ/2 0)))
      ∙ sym (IsGroupHom.pres· (coHomHom 0 diag .snd) O.pr O.qr)
    point : (a b : 𝔽) → Iso.fun (values _) L.class (a , b) ≡ Iso.fun (values _) L.sum (a , b)
    point = ℤ/2-elim (ext L.class L.sum L.right L.right-law)
      (ℤ/2-elim (ext L.class L.sum L.left L.left-law fone) (ext L.class L.sum diag diagonal fone))
    agreement = isoFunInjective (values _) L.class L.sum (funExt λ p → point (p .fst) (p .snd))
  actual : (P : Type₀) → AbGroupEquiv (coHomGr 0 ℤ/2 P) (A.V P)
  actual P .fst = A.A.radial P
  actual P .snd = makeIsGroupHom (L.additive agreement P)

actual : (P : Type₀) (s t : ℕ) → AbGroupEquiv (coHomGr t ℤ/2 P) (Add.At.V ℤ/2 s t P)
actual P s zero = Zero.actual s P
actual P s (suc n) = Add.Positive.actual ℤ/2 s n P
