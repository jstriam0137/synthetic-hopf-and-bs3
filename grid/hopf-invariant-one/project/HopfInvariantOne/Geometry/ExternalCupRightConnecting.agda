{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.ExternalCupRightConnecting where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; suc; _+_; +-suc)
open import Cubical.HITs.SmashProduct.Base using (_⋀∙_; _⋀→∙_)
open import Cubical.HITs.Susp.Base using (Susp∙)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRed; coHomFun∙)
import HopfInvariantOne.Geometry.CofiberCounit as Cof
import HopfInvariantOne.Geometry.CofiberCohomologyExact as Exact
import HopfInvariantOne.Geometry.CofiberCohomologyConnecting as LES
import HopfInvariantOne.Geometry.SmashCofiberRightConnecting as Compare
import HopfInvariantOne.Geometry.ExternalSquareProduct as Cup
import HopfInvariantOne.Geometry.RightSuspensionSmashCupOrientation as Orientation
import HopfInvariantOne.Geometry.ReducedDegreeTransportPullback as Degree

module At (X : Pointed₀) {A B : Pointed₀} (g : A →∙ B) (i j : ℕ) where
  private
    p = 3 + i
    q = 3 + j
    d = p + q
    ix = idfun∙ X
    smashed = ix ⋀→∙ g
    module K = Degree.At (p + suc q) (suc d) (+-suc p q) using (cast; natural)
    module S = Compare.Right X g using (module C; module S; connecting-square)
    module L = LES.Sequence g ℤ/2 q using (module C; module S; connecting)
    module M = LES.Sequence smashed ℤ/2 d using (connecting)
    module F = Exact.Functor ℤ/2 (suc d) using (compose)
    cf = Cof.connecting∙ (g .fst)
    cs = Cof.connecting∙ (smashed .fst)
  abstract
    boundary : (x : coHomRed p ℤ/2 X) (y : coHomRed q ℤ/2 A)
      → M.connecting .fst (Cup.At.cross X A p q x y)
        ≡ coHomFun∙ {G = ℤ/2} (suc d) S.C.forward (K.cast (X ⋀∙ L.C.Cofiber) (Cup.At.cross X L.C.Cofiber p (suc q) x (L.connecting .fst y)))
    boundary x y = cong (coHomFun∙ {G = ℤ/2} (suc d) cs) (sym (Orientation.At.orientation i j X A x y))
      ∙ F.compose cs S.S.forward z ∙ cong (λ h → coHomFun∙ {G = ℤ/2} (suc d) h z) S.connecting-square
      ∙ sym (F.compose S.C.forward (ix ⋀→∙ cf) z)
      ∙ cong (coHomFun∙ {G = ℤ/2} (suc d) S.C.forward) (K.natural (ix ⋀→∙ cf) raw
        ∙ cong (K.cast (X ⋀∙ L.C.Cofiber)) (Cup.Pullback.natural ix cf p (suc q) x (L.S.up {A = A} .fst y)
          ∙ cong (λ a → Cup.At.cross X L.C.Cofiber p (suc q) a (L.connecting .fst y)) (Exact.Functor.identity ℤ/2 p X x)))
      where
      raw : coHomRed (p + suc q) ℤ/2 (X ⋀∙ Susp∙ (typ A))
      raw = Cup.At.cross X (Susp∙ (typ A)) p (suc q) x (L.S.up {A = A} .fst y)
      z : coHomRed (suc d) ℤ/2 (X ⋀∙ Susp∙ (typ A))
      z = K.cast (X ⋀∙ Susp∙ (typ A)) raw
