{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.UniversalSmashCupLine where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv using (equivToIso)
open import Cubical.Foundations.Isomorphism using (isoFunInjective)
open import Cubical.Data.Nat using (ℕ; _+_)
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.HITs.SmashProduct.Base using (_⋀∙_; _⋀→∙_)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM∙)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.Group.Morphisms using (isInjective; IsGroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom; GroupEquiv→GroupHom; isInjective→isMono)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRed; coHomRedGr; coHomFun∙; 0ₕ∙)
import Cubical.HITs.SetTruncation as ST
import HopfInvariantOne.Geometry.ModTwoFundamentalCofiber as F
import HopfInvariantOne.Geometry.TwoFundamentalSmashDetection as Both
import HopfInvariantOne.Geometry.ExternalSquareProduct as Cup
import HopfInvariantOne.Geometry.SphereFundamentalCross as Sphere
import HopfInvariantOne.Geometry.SphereExternalCoefficient as Coefficient
import HopfInvariantOne.Geometry.ColoredJoinSphereShift as Change

module At (i j : ℕ) where
  private
    p = 3 + i
    q = 3 + j
    d = p + q
    K = EM∙ ℤ/2
    S = S₊∙
    u = F.At.fundamental i
    v = F.At.fundamental j
    module B = Both.At i j using (read; injective)
    module O = Coefficient.At p q using (orientation; module Oriented)
    module T = Sphere.Top d using (generator; nonzero; nonzero→generator)
    orient = Change.pull ℤ/2 d O.orientation
    arrow = GroupEquiv→GroupHom orient
    first-factor = Cup.Pullback.natural u (idfun∙ (K q)) p q
    second-factor = Cup.Pullback.natural (idfun∙ (S p)) v p q
    U : (n : ℕ) → coHomRed n ℤ/2 (K n)
    U n = ST.∣ idfun∙ (K n) ∣₂
  H = coHomRedGr d ℤ/2 (K p ⋀∙ K q)
  universal : H .fst
  universal = Cup.At.cross (K p) (K q) p q (U p) (U q)
  read : AbGroupHom H (coHomRedGr d ℤ/2 (S d))
  read = compGroupHom B.read arrow
  abstract
    faithful : isInjective read
    faithful x e = B.injective x (isoFunInjective (equivToIso (orient .fst)) _ _ (e ∙ sym (IsGroupHom.pres1 (orient .snd))))
    reads-universal : read .fst universal ≡ T.generator
    reads-universal = cong (arrow .fst) (cong restriction
      (first-factor (U p) (U q) ∙ cong₂ (Cup.At.cross (S p) (K q) p q) (cong ST.∣_∣₂ (∘∙-idʳ u)) (cong ST.∣_∣₂ (∘∙-idʳ (idfun∙ (K q)))))
      ∙ second-factor (Sphere.Top.generator p) (U q)
      ∙ cong₂ (Cup.At.cross (S p) (S q) p q) (cong ST.∣_∣₂ (∘∙-idˡ u)) (cong ST.∣_∣₂ (∘∙-idʳ v)))
      ∙ O.Oriented.on-fundamental O.orientation
      where
      restriction : coHomRed d ℤ/2 (S p ⋀∙ K q) → coHomRed d ℤ/2 (S p ⋀∙ S q)
      restriction = coHomFun∙ {G = ℤ/2} d (idfun∙ (S p) ⋀→∙ v)
    nonzero : ¬ (universal ≡ 0ₕ∙ d)
    nonzero e = T.nonzero (sym reads-universal ∙ cong (read .fst) e ∙ IsGroupHom.pres1 (read .snd))
    unique-nonzero : (x : H .fst) → ¬ (x ≡ 0ₕ∙ d) → x ≡ universal
    unique-nonzero x nz = isInjective→isMono read faithful {x = x} {y = universal}
      (T.nonzero→generator (read .fst x) (λ e → nz (faithful x e)) ∙ sym reads-universal)
