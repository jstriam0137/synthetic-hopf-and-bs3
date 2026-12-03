{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.RightSuspensionSmashCupOrientation where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv using (equivToIso)
open import Cubical.Foundations.Isomorphism using (isoFunInjective)
import Cubical.Data.Empty
open import Cubical.Data.Nat using (ℕ; suc; _+_; +-suc)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.HITs.SmashProduct.Base using (_⋀∙_; _⋀→∙_)
open import Cubical.HITs.Susp.Base using (Susp∙; suspFun∙)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM∙)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRed; coHomFun∙; 0ₕ∙)
import Cubical.HITs.SetTruncation as ST
import HopfInvariantOne.Geometry.CofiberCohomologyExact as Exact
import HopfInvariantOne.Geometry.CofiberCohomologyConnecting as LES
import HopfInvariantOne.Geometry.SmashCofiberRightConnecting as Boundary
import HopfInvariantOne.Geometry.RightSuspensionSmashNaturality as Square
import HopfInvariantOne.Geometry.ReducedDegreeTransportPullback as Degree
import HopfInvariantOne.Geometry.ExternalSquareProduct as Cup
import HopfInvariantOne.Geometry.SphereFundamentalCross as Sphere
import HopfInvariantOne.Geometry.ColoredJoinSphereShift as Change
import HopfInvariantOne.Geometry.UniversalSmashPairingTest as Test

-- The suspension is exactly the LES suspension. The comparison is exactly
-- the equivalence already used by the cofiber boundary of the second factor.
module At (i j : ℕ) where
  private
    p = 3 + i
    q = 3 + j
    d = p + q
    SX = λ (X : Pointed₀) → Susp∙ (typ X)
    K = EM∙ ℤ/2
    module C = Degree.At (p + suc q) (suc d) (+-suc p q) using (cast; natural; faithful-zero)
    module U = LES.Suspension ℤ/2 q using (up; down; down-up; up-natural)
    module D = LES.Suspension ℤ/2 d using (up; down; up-down; down-natural)
    module E = Exact.Functor ℤ/2 (suc d) using (compose)
    module R (X Y : Pointed₀) = Boundary.SuspensionSmashRight X Y using (forward; equivalence)
    raised : (X Y : Pointed₀) → coHomRed p ℤ/2 X → coHomRed q ℤ/2 Y → coHomRed (suc d) ℤ/2 (X ⋀∙ SX Y)
    raised X Y x y = C.cast (X ⋀∙ SX Y) (Cup.At.cross X (SX Y) p (suc q) x (U.up .fst y))
    op : Test.At.Pairing i j
    op X Y x y = D.down .fst (coHomFun∙ (suc d) (R.forward X Y) (raised X Y x y))
    natural : {X Y X′ Y′ : Pointed₀} (f : X →∙ X′) (g : Y →∙ Y′) (x : coHomRed p ℤ/2 X′) (y : coHomRed q ℤ/2 Y′)
      → coHomFun∙ d (f ⋀→∙ g) (op X′ Y′ x y) ≡ op X Y (coHomFun∙ p f x) (coHomFun∙ q g y)
    natural {X} {Y} {X′} {Y′} f g x y = D.down-natural (f ⋀→∙ g) _ ∙ cong (D.down .fst)
      (E.compose (suspFun∙ ((f ⋀→∙ g) .fst)) (R.forward X′ Y′) z
        ∙ cong (λ h → coHomFun∙ (suc d) h z) (sym (Square.At.square f g))
        ∙ sym (E.compose (R.forward X Y) (f ⋀→∙ sg) z)
        ∙ cong (coHomFun∙ (suc d) (R.forward X Y)) (C.natural (f ⋀→∙ sg) _
          ∙ cong (C.cast (X ⋀∙ SX Y)) (Cup.Pullback.natural f sg p (suc q) x (U.up .fst y)
            ∙ cong (Cup.At.cross X (SX Y) p (suc q) (coHomFun∙ p f x)) (U.up-natural g y))))
      where
      sg = suspFun∙ (g .fst)
      z = raised X′ Y′ x y
    module N = Test.At.From i j op (λ X Y f g → natural f g ST.∣ idfun∙ (K p) ∣₂ ST.∣ idfun∙ (K q) ∣₂
      ∙ cong₂ (op X Y) (cong ST.∣_∣₂ (∘∙-idʳ f)) (cong ST.∣_∣₂ (∘∙-idʳ g))) using (sphere-value; module Nonzero)
    S = S₊∙ p
    T = S₊∙ q
    orient = Change.pull ℤ/2 (suc d) (R.equivalence S T)
    susp-gen : U.up .fst (Sphere.Top.generator q) ≡ Sphere.Top.generator (suc q)
    susp-gen = Sphere.Top.nonzero→generator (suc q) _ λ e → Sphere.Top.nonzero q
      (sym (U.down-up (Sphere.Top.generator q)) ∙ cong (U.down .fst) e ∙ IsGroupHom.pres1 (U.down .snd))
    raw = Cup.At.cross S (SX T) p (suc q) (Sphere.Top.generator p) (U.up .fst (Sphere.Top.generator q))
    gen : raw ≡ Cup.At.cross S (S₊∙ (suc q)) p (suc q) (Sphere.Top.generator p) (Sphere.Top.generator (suc q))
    gen = cong (Cup.At.cross S (SX T) p (suc q) (Sphere.Top.generator p)) susp-gen
    spherical : N.sphere-value ≡ 0ₕ∙ d → Cubical.Data.Empty.⊥
    spherical e = Sphere.At.fundamental-nonzero p (suc q) (sym gen ∙ C.faithful-zero (S ⋀∙ SX T) raw
      (isoFunInjective (equivToIso (orient .fst)) _ _
        (sym (D.up-down _) ∙ cong (D.up .fst) e ∙ IsGroupHom.pres1 (D.up .snd) ∙ sym (IsGroupHom.pres1 (orient .snd)))))
  abstract
    desuspends : (X Y : Pointed₀) (x : coHomRed p ℤ/2 X) (y : coHomRed q ℤ/2 Y)
      → op X Y x y ≡ Cup.At.cross X Y p q x y
    desuspends = N.Nonzero.agrees spherical
    orientation : (X Y : Pointed₀) (x : coHomRed p ℤ/2 X) (y : coHomRed q ℤ/2 Y)
      → coHomFun∙ (suc d) (R.forward X Y) (raised X Y x y) ≡ D.up .fst (Cup.At.cross X Y p q x y)
    orientation X Y x y = sym (D.up-down _) ∙ cong (D.up .fst) (desuspends X Y x y)
