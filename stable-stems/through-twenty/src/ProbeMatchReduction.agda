{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ProbeMatchReduction where

-- Separate the integral and mod-two inputs of the double-loop
-- comparison. The axis marking removes the second summand in
-- degree 51. Projective restriction kills the other two even
-- degree ambiguities on the integral factor.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous using (→∙Homogeneous≡)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isHomogeneousEM; isConnectedEM)
open import Cubical.Data.Nat using (ℕ; _+_)
open import Cubical.Data.Nat.Order using (_≤_)
open import Cubical.Data.Unit using (tt)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.HITs.SetTruncation using (∣_∣₂; squash₂)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomHom∙; coHomFun∙; 0ₕ∙; _+ₕ∙_)
open import HopfInvariantOne.Geometry.SteenrodConnecting using (Sq⁺∙; SqRed⁺)
open import AdamsTerms using (H)
open import SuspendedProjectiveClass using (K)
open import Cubical.Homotopy.Connected using (isConnectedSubtr)
import HopfInvariantOne.Geometry.CofiberCohomologyExact as Exact
open IsGroupHom
open import Cubical.Data.Sum.Base using (inl; inr)
open import ProbeComparisonRanks using (Line)
open import TowerProbeComparison using (module I)
open import SteenrodCoefficient using (module Window)
import SingleEMBasis
open import HopfInvariantOne.Geometry.ProductCohomologyRange using (left-inclusion; right-inclusion)
open import Cubical.Homotopy.EilenbergMacLane.Base using (hLevelEM)
open import HopfInvariantOne.SteenrodSource.SqExtended using (Sq⁺)
open import PointwiseAdemNormalForm using (adem)
open import PointwiseAdem using (E; add)
open import MarkedHighNull using (B)
import ProbeComparisonRange as Range
import ProbeComparisonProduct as Product
import ProbeComparisonRanks as Ranks
import ProbeIntegralLoopClasses as Letters
open import ProjectiveOverlap using (clear)
open import TowerProbeTests using (module FirstTest)

p : B →∙ I.Z
p = fst , refl
q : B →∙ K 51
q = snd , refl
i = left-inclusion I.Z (K 51)
j = right-inclusion I.Z (K 51)
module Over {W U W′ : Pointed₀} (to-U : W →∙ U) (line : W →∙ B)
    (X V : U →∙ K 51) (equal : (w : typ W) → fst q (fst line w) ≡ fst V (fst to-U w))
    (e : (w : typ W) → Sq⁺ 47 4 (fst I.s (fst p (fst line w))) ≡ fst X (fst to-U w))
    (zero₅ : SqRed⁺ 51 1 ∣ X ∣₂ ≡ 0ₕ∙ 52)
    (res : W′ →∙ W) (r₀ : W′ →∙ FirstTest.X) (a : FirstTest.X →∙ I.Z)
    (cover : (w : typ W′) → fst p (fst line (fst res w)) ≡ fst a (fst r₀ w)) where
  χ = I.s ∘∙ (p ∘∙ line)
  Y = Sq⁺∙ 51 1 ∘∙ V

  module Split (d : ℕ) (b : 2 + d ≤ 82) where
    private
      module A = Product.Split d b {I.Z} {K 51} Range.integral
        (isConnectedSubtr 42 10 (isConnectedEM 51)) using (combine)
      module F = Exact.Functor ℤ/2 d using (compose; homotopy)
    abstract
      parts : (z : fst (H B d)) → coHomFun∙ d line z ≡
        coHomFun∙ d (p ∘∙ line) (coHomFun∙ d i z) +ₕ∙ coHomFun∙ d (V ∘∙ to-U) (coHomFun∙ d j z)
      parts z = cong (coHomFun∙ d line) (A.combine z)
        ∙ pres· (snd (coHomHom∙ d line)) (coHomFun∙ d p (coHomFun∙ d i z))
          (coHomFun∙ d q (coHomFun∙ d j z))
        ∙ cong₂ _+ₕ∙_ (F.compose line p (coHomFun∙ d i z))
          (F.compose line q (coHomFun∙ d j z)
            ∙ F.homotopy (q ∘∙ line) (V ∘∙ to-U) equal (coHomFun∙ d j z))

  abstract
    sq-1-4-47 : (x : E 47) → Sq⁺ 51 1 (Sq⁺ 47 4 x) ≡ Sq⁺ 47 5 x
    sq-1-4-47 = adem 47 1 4 tt

    fourth : (w : typ W) → Sq⁺ 47 4 (fst χ w) ≡ fst X (fst to-U w)
    fourth w = e w

    fifth : SqRed⁺ 47 5 ∣ χ ∣₂ ≡ 0ₕ∙ 52
    fifth = cong ∣_∣₂ (→∙Homogeneous≡ {g∙ = (Sq⁺∙ 51 1 ∘∙ X) ∘∙ to-U}
        (isHomogeneousEM {G = ℤ/2} 52) (funExt λ w →
          sym (sq-1-4-47 (fst χ w)) ∙ cong (Sq⁺ 51 1) (fourth w)))
      ∙ cong (coHomFun∙ 52 to-U) zero₅ ∙ pres1 (snd (coHomHom∙ 52 to-U))

  private
    module A (d : ℕ) = AbGroupStr (snd (H W d))
    module L (d : ℕ) (u : fst (H W d)) where
      abstract
        left : (z t : fst (H W d)) → Line u z → t ≡ 0ₕ∙ d → Line u (z +ₕ∙ t)
        left z t v e = subst (Line u) (sym (cong (z +ₕ∙_) e ∙ A.+IdR d _)) v
        right : (z t : fst (H W d)) → z ≡ 0ₕ∙ d → Line u t → Line u (z +ₕ∙ t)
        right z t e v = subst (Line u) (sym (cong (_+ₕ∙ t) e ∙ A.+IdL d _)) v

    module Pull {D : Pointed₀} (d : ℕ) (l : W →∙ D) (u : fst (H D d)) where
      abstract
        line-image : (z : fst (H D d)) → Line u z → (y : fst (H W d)) → coHomFun∙ d l u ≡ y →
          Line y (coHomFun∙ d l z)
        line-image z e y r = T.map (λ where
          (inl p) → inl (cong (coHomFun∙ d l) p ∙ pres1 (snd (coHomHom∙ d l)))
          (inr p) → inr (cong (coHomFun∙ d l) p ∙ r)) e

  abstract
    low : (z : fst (H B 50)) → Line (SqRed⁺ 47 3 ∣ χ ∣₂) (coHomFun∙ 50 line z)
    low z = subst (Line (SqRed⁺ 47 3 ∣ χ ∣₂)) (sym (Split.parts 50 (30 , refl) z))
      (L.left 50 (SqRed⁺ 47 3 ∣ χ ∣₂)
        (coHomFun∙ 50 (p ∘∙ line) (coHomFun∙ 50 i z)) (coHomFun∙ 50 (V ∘∙ to-U) (coHomFun∙ 50 j z))
        (Pull.line-image 50 (p ∘∙ line) Letters.Degree50.word
        (coHomFun∙ 50 i z) (Letters.Degree50.all (coHomFun∙ 50 i z)) (SqRed⁺ 47 3 ∣ χ ∣₂)
        (cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM {G = ℤ/2} 50) refl)))
        (cong (coHomFun∙ 50 (V ∘∙ to-U)) (Product.below (K 51) 50 (isConnectedEM 51) _)
          ∙ pres1 (snd (coHomHom∙ 50 (V ∘∙ to-U)))))

    middle : (z : fst (H B 51)) → coHomFun∙ 51 j z ≡ 0ₕ∙ 51 →
      Line ∣ X ∘∙ to-U ∣₂ (coHomFun∙ 51 line z)
    middle z e = subst (Line ∣ X ∘∙ to-U ∣₂) (sym (Split.parts 51 (29 , refl) z))
      (L.left 51 ∣ X ∘∙ to-U ∣₂
        (coHomFun∙ 51 (p ∘∙ line) (coHomFun∙ 51 i z)) (coHomFun∙ 51 (V ∘∙ to-U) (coHomFun∙ 51 j z))
        (Pull.line-image 51 (p ∘∙ line) Letters.Degree51.word
        (coHomFun∙ 51 i z) (Letters.Degree51.all (coHomFun∙ 51 i z)) ∣ X ∘∙ to-U ∣₂
        (cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM {G = ℤ/2} 51) (funExt fourth))))
        (cong (coHomFun∙ 51 (V ∘∙ to-U)) e ∙ pres1 (snd (coHomHom∙ 51 (V ∘∙ to-U)))))

    next : (z : fst (H B 52)) → Line ∣ Y ∘∙ to-U ∣₂ (coHomFun∙ 52 line z)
    next z = subst (Line ∣ Y ∘∙ to-U ∣₂) (sym (Split.parts 52 (28 , refl) z))
      (L.right 52 ∣ Y ∘∙ to-U ∣₂
        (coHomFun∙ 52 (p ∘∙ line) (coHomFun∙ 52 i z)) (coHomFun∙ 52 (V ∘∙ to-U) (coHomFun∙ 52 j z))
        gap (Pull.line-image 52 (V ∘∙ to-U) (SqRed⁺ 51 1 ∣ idfun∙ (K 51) ∣₂)
        (coHomFun∙ 52 j z) (Ranks.one (SingleEMBasis.Window.generate 50 1 (49 , refl)) (coHomFun∙ 52 j z)) ∣ Y ∘∙ to-U ∣₂
        (cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM {G = ℤ/2} 52) refl))))
      where
      gap : coHomFun∙ 52 (p ∘∙ line) (coHomFun∙ 52 i z) ≡ 0ₕ∙ 52
      gap = T.rec (squash₂ _ _) (λ where
        (inl a) → cong (coHomFun∙ 52 (p ∘∙ line)) a ∙ pres1 (snd (coHomHom∙ 52 (p ∘∙ line)))
        (inr a) → cong (coHomFun∙ 52 (p ∘∙ line)) a
          ∙ cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM {G = ℤ/2} 52) refl) ∙ fifth)
        (Letters.Degree52.all (coHomFun∙ 52 i z))

  private
    module Restrict (d : ℕ) (empty : (z : fst (H FirstTest.X d)) → z ≡ 0ₕ∙ d) where
      module F = Exact.Functor ℤ/2 d using (compose; homotopy)
      r = r₀
      abstract
        vanishes : (z : fst (H I.Z d)) →
          coHomFun∙ d res (coHomFun∙ d (p ∘∙ line) z) ≡ 0ₕ∙ d
        vanishes z = F.compose res (p ∘∙ line) z
          ∙ F.homotopy ((p ∘∙ line) ∘∙ res) (a ∘∙ r) cover z
          ∙ sym (F.compose r a z)
          ∙ cong (coHomFun∙ d r) (empty (coHomFun∙ d a z))
          ∙ pres1 (snd (coHomHom∙ d r))
    abstract
      gap50 : (z : fst (H FirstTest.X 50)) → z ≡ 0ₕ∙ 50
      gap50 = ST.elim (λ _ → ST.isSetPathImplicit) λ f → T.rec (squash₂ _ _) (cong ∣_∣₂)
        (clear 39 5 (K 50) (isConnectedEM 50) (hLevelEM ℤ/2 50) f)

  abstract
    first-thin : coHomFun∙ 50 res (SqRed⁺ 47 3 ∣ χ ∣₂) ≡ 0ₕ∙ 50
    first-thin = cong (coHomFun∙ 50 res)
      (cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM {G = ℤ/2} 50) refl))
      ∙ Restrict.vanishes 50 gap50 Letters.Degree50.word

    last-thin : (z : fst (H B 58)) →
      coHomFun∙ 58 res (coHomFun∙ 58 line z) ≡
        coHomFun∙ 58 res (coHomFun∙ 58 (V ∘∙ to-U) (coHomFun∙ 58 j z))
    last-thin z = cong (coHomFun∙ 58 res) (Split.parts 58 (22 , refl) z)
      ∙ pres· (snd (coHomHom∙ 58 res)) (coHomFun∙ 58 (p ∘∙ line) (coHomFun∙ 58 i z))
          (coHomFun∙ 58 (V ∘∙ to-U) (coHomFun∙ 58 j z))
      ∙ cong (_+ₕ∙ coHomFun∙ 58 res (coHomFun∙ 58 (V ∘∙ to-U) (coHomFun∙ 58 j z)))
          (Restrict.vanishes 58 FirstTest.gap (coHomFun∙ 58 i z))
      ∙ AbGroupStr.+IdL (snd (H W′ 58)) _
