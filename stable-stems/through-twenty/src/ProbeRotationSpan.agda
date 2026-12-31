{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ProbeRotationSpan where

-- A basis adapted to the low transgressions. One direction is
-- detected on the base, the others are the Bockstein of top and R.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed.Homogeneous using (→∙Homogeneous≡)
open import Cubical.Data.List.Base using ([]; _∷_)
open import Cubical.Data.Unit using (tt)
open import Cubical.Homotopy.Connected using (isConnectedSubtr)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isConnectedEM; isHomogeneousEM)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomHom∙; coHomFun∙; _+ₕ∙_)
open import HopfInvariantOne.Geometry.SteenrodConnecting using (SqRed⁺)
open import HopfInvariantOne.Geometry.CofiberCohomologyExact using (module Functor)
open import AdamsTerms using (H; module At)
open import SuspendedProjectiveClass using (K)
open import Cubical.HITs.SetTruncation using (∣_∣₂)
open IsGroupHom
open import ProbeCalibratedBasis

open import ProbeCalibrationClasses
open import BinarySubspace using (Subspace; pull; has; add; prop; base)
open import SteenrodCoefficient using (module Window)
open import ProbeComparisonProduct using (module Split; _∧c_)
open import Cubical.Algebra.AbGroup.Base
open import ProbeComparisonProduct using (below)
import SingleEMBasis
import ProbeAdem

A = SqRed⁺ 51 4 ∣ q₃ ∣₂
B = SqRed⁺ 54 1 top
C = SqRed⁺ 53 2 ∣ q₅ ∣₂
private module Four = Window 50 4 using (all; on-point; u)
private module Two = Window 52 2 using (all; on-point; u)
private
  module F = Functor ℤ/2 55 using (compose; homotopy)
  module T₁ = Split 55 (25 , refl) {K 53} {K 59}
    (isConnectedSubtr 42 12 (isConnectedEM 53)) (isConnectedSubtr 42 18 (isConnectedEM 59))
    using (D; combine; l; p; q; r)
  module T₂ = Split 55 (25 , refl) {K 51} {T₁.D}
    (isConnectedSubtr 42 10 (isConnectedEM 51))
    (isConnectedSubtr 42 12 (isConnectedEM 53) ∧c isConnectedSubtr 42 18 (isConnectedEM 59))
    using (combine; l; q; r)
  module G = AbGroupStr (snd (H Y 55))

module On (P : Subspace (H Y 55)) (a : has P A) (b : has P B) (r : has P R) where
  private
    P0 = pull P (coHomHom∙ 55 q₃)
    P1 = pull P (coHomHom∙ 55 q₅)
    P2 = pull P (coHomHom∙ 55 q₆)
    abstract
      c : has P C
      c = subst (has P) (G.+Assoc A A C ∙ cong (G._+ C) (At.red-two Y 55 A)
        ∙ G.+IdL C) (add P A R a r)

      line0 : (x : fst (H (K 51) 55)) → has P (coHomFun∙ 55 q₃ x)
      line0 = Four.all (SingleEMBasis.Window.generate 50 4 (46 , refl))
        (has P0) (prop P0) (base P0) (add P0)
        (subst (has P) (sym
           (cong (coHomFun∙ 55 q₃) (sym (Four.on-point (3 ∷ 1 ∷ []) refl)
               ∙ transportRefl (SqRed⁺ 52 3 (SqRed⁺ 51 1 Four.u)))
             ∙ cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM {G = ℤ/2} 55) refl)
             ∙ sym (ProbeAdem.Rotation.first-two Y ∣ q₃ ∣₂))) b ,
         subst (has P) (sym
           (cong (coHomFun∙ 55 q₃) (sym (Four.on-point (4 ∷ []) refl)
               ∙ transportRefl (SqRed⁺ 51 4 Four.u))
             ∙ cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM {G = ℤ/2} 55) refl))) a , tt)

      line1 : (x : fst (H (K 53) 55)) → has P (coHomFun∙ 55 q₅ x)
      line1 = Two.all (SingleEMBasis.Window.generate 52 2 (50 , refl))
        (has P1) (prop P1) (base P1) (add P1)
        (subst (has P) (sym
           (cong (coHomFun∙ 55 q₅) (sym (Two.on-point (2 ∷ []) refl)
               ∙ transportRefl (SqRed⁺ 53 2 Two.u))
             ∙ cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM {G = ℤ/2} 55) refl))) c , tt)

      line2 : (x : fst (H (K 59) 55)) → has P (coHomFun∙ 55 q₆ x)
      line2 x = subst (has P2) (sym (below (K 59) 55 (isConnectedSubtr 57 3 (isConnectedEM 59)) x)) (base P2)

      tail : (w : fst (H T₁.D 55)) → has P (coHomFun∙ 55 T₂.q w)
      tail w = subst (has P) (sym (cong (coHomFun∙ 55 T₂.q) (T₁.combine w)
        ∙ pres· (snd (coHomHom∙ 55 T₂.q)) (coHomFun∙ 55 T₁.p x) (coHomFun∙ 55 T₁.q y)
        ∙ cong₂ _+ₕ∙_ (F.compose T₂.q T₁.p x ∙ F.homotopy _ q₅ (λ _ → refl) x)
                       (F.compose T₂.q T₁.q y ∙ F.homotopy _ q₆ (λ _ → refl) y)))
        (add P _ _ (line1 x) (line2 y))
        where
        x : fst (H (K 53) 55)
        x = coHomFun∙ 55 T₁.l w
        y : fst (H (K 59) 55)
        y = coHomFun∙ 55 T₁.r w

  abstract
    all : (z : fst (H Y 55)) → has P z
    all z = subst (has P) (sym (T₂.combine z))
      (add P _ _ (line0 (coHomFun∙ 55 T₂.l z)) (tail (coHomFun∙ 55 T₂.r z)))
