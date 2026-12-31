{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ProbeR43Signal where

-- The primary correction is read by one character. On the two
-- factors where a restriction is zero we use the constant map.

open import Cubical.Foundations.Prelude
open import HopfInvariantOne.SteenrodSource.SqExtended using (Sq⁺)
open import PointwiseAdem using (E; add)
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous using (→∙Homogeneous≡)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isHomogeneousEM)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Data.Bool using (false; true)
open import Cubical.Data.Unit using (tt)
open import Cubical.HITs.SetTruncation using (∣_∣₂)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomHom∙; coHomFun∙; 0ₕ∙; _+ₕ∙_)
open import HopfInvariantOne.Algebra.AugmentedTensorContraction using (Scalars)
open import SuspendedProjectiveClass using (K)
open import AdamsTerms using (H)

private module R43PrimaryGaps where
  -- The character Sq⁴ Sq⁴ Sq² vanishes for formal reasons if the
  -- first and third following cohomology groups are zero.
  open IsGroupHom

  open import HopfInvariantOne.Geometry.SteenrodConnecting using (SqRed⁺; SqRed⁺Hom)
  open import PointwiseAdemNormalForm using (adem)
  import Cubical.HITs.SetTruncation as ST

  private
   abstract
    sq-2-2-53 : (x : E 53) → (Sq⁺ 55 2 (Sq⁺ 53 2 x)) ≡ (Sq⁺ 54 3 (Sq⁺ 53 1 x))
    sq-2-2-53 = adem 53 2 2 tt

    sq-4-4-55 : (x : E 55) → (Sq⁺ 59 4 (Sq⁺ 55 4 x)) ≡ (add 63 (Sq⁺ 57 6 (Sq⁺ 55 2 x)) (Sq⁺ 56 7 (Sq⁺ 55 1 x)))
    sq-4-4-55 = adem 55 4 4 tt

  module Over (P : Pointed₀)
      (first : (x : fst (H P 54)) → x ≡ 0ₕ∙ 54)
      (third : (x : fst (H P 56)) → x ≡ 0ₕ∙ 56) where
    private
      abstract
        two : (x : fst (H P 53)) →
          SqRed⁺ 55 2 (SqRed⁺ 53 2 x) ≡ SqRed⁺ 54 3 (SqRed⁺ 53 1 x)
        two = ST.elim (λ _ → ST.isSetPathImplicit)
          (λ f → cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM {G = ℤ/2} 57)
            (funExt λ y → sq-2-2-53 (fst f y))))
        four : (x : fst (H P 55)) → SqRed⁺ 59 4 (SqRed⁺ 55 4 x) ≡
          SqRed⁺ 57 6 (SqRed⁺ 55 2 x) +ₕ∙ SqRed⁺ 56 7 (SqRed⁺ 55 1 x)
        four = ST.elim (λ _ → ST.isSetPathImplicit) λ f →
          cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM {G = ℤ/2} 63)
            (funExt λ y → sq-4-4-55 (fst f y)))
      module V = AbGroupStr (snd (H P 63))

    abstract
      vanishes : (x : fst (H P 53)) → SqRed⁺ 59 4 (SqRed⁺ 55 4 (SqRed⁺ 53 2 x)) ≡ 0ₕ∙ 63
      vanishes x = four (SqRed⁺ 53 2 x)
        ∙ cong₂ V._+_
          (cong (SqRed⁺ 57 6) (two x ∙ cong (SqRed⁺ 54 3) (first _) ∙ pres1 (snd (SqRed⁺Hom 54 3)))
            ∙ pres1 (snd (SqRed⁺Hom 57 6)))
          (cong (SqRed⁺ 56 7) (third _) ∙ pres1 (snd (SqRed⁺Hom 56 7)))
        ∙ V.+IdR _

open IsGroupHom

open import HopfInvariantOne.Geometry.SteenrodConnecting using (SqRed⁺; SqRed⁺Hom; SqRed⁺-natural)
open import ProbeWideMark using (W; character; π; agrees)
open import ProbeR43Primary using (source)
open import TowerProbe using (G; P; p; v; r; ip; iv)
open import TowerProbeComparison using (g)
open import ProbeComparisonEntries using (ν)
import ProbeCharacterInputs as Inputs
import ProbeFirstMonomial
import ProbeJointCharacter
import ProbeJointWords
import TowerProbeLines as L
import TowerProbeSecond as S
import HopfInvariantOne.Geometry.CofiberCohomologyExact

import Cubical.HITs.SetTruncation as ST

test : AbGroupHom (H W 53) Scalars
test = compGroupHom (SqRed⁺Hom 53 2) (compGroupHom (SqRed⁺Hom 55 4) character)
signal = compGroupHom (coHomHom∙ 53 source) test
module B = AbGroupStr (snd Scalars)

private
  module D = Inputs.Given ProbeFirstMonomial.pair using (i; integral; whole)
  module J = ProbeJointCharacter.With L.χp S.χv′ D.i using (base)
  module V = ProbeJointWords.On L.χp S.χv′ D.i D.whole Inputs.projective Inputs.second D.integral
    using (v422)
  module Gap = R43PrimaryGaps.Over P L.gap54 L.gap56 using (vanishes)

  pull : {X : Pointed₀} → X →∙ G → fst (H G 53) → fst (H X 53)
  pull = coHomFun∙ 53

  sq : {X : Pointed₀} → fst (H X 53) → fst (H X 59)
  sq {X} x = SqRed⁺ 55 4 (SqRed⁺ 53 2 x)
  abstract
    natural : {X Y : Pointed₀} (f : X →∙ Y) (x : fst (H Y 53)) →
      coHomFun∙ 59 f (sq {Y} x) ≡ sq {X} (coHomFun∙ 53 f x)
    natural f x = SqRed⁺-natural 55 4 f (SqRed⁺ 53 2 x) ∙ cong (SqRed⁺ 55 4) (SqRed⁺-natural 53 2 f x)

    axes : (x : fst (H G 53)) → fst signal x ≡
      fst L.χp (sq {P} (pull ip x)) B.+ fst S.χv′ (sq {K 51} (pull iv x))
    axes x = cong (fst character) (sym (natural source x)
        ∙ sym (HopfInvariantOne.Geometry.CofiberCohomologyExact.Functor.compose ℤ/2 59 π g (sq {G} x)))
      ∙ agrees (coHomFun∙ 59 g (sq {G} x)) ∙ J.base (sq {G} x)
      ∙ cong₂ B._+_ (cong (fst L.χp) (natural ip x)) (cong (fst S.χv′) (natural iv x))

    on-p : (x : fst (H P 53)) → pull ip (coHomFun∙ 53 p x) ≡ x
    on-p = ST.elim (λ _ → ST.isSetPathImplicit) λ f →
      cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM {G = ℤ/2} 53) refl)

    off : {X Y : Pointed₀} (a : X →∙ G) (b : G →∙ Y) →
      ((x : typ X) → fst b (fst a x) ≡ pt Y) → (z : fst (H Y 53)) →
      pull a (coHomFun∙ 53 b z) ≡ 0ₕ∙ 53
    off a b e = ST.elim (λ _ → ST.isSetPathImplicit) λ f →
      cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM {G = ℤ/2} 53) (funExt λ x → cong (fst f) (e x) ∙ snd f))

    drop : {X : Pointed₀} (ψ : AbGroupHom (H X 59) Scalars) {z : fst (H X 53)} →
      z ≡ 0ₕ∙ 53 → fst ψ (sq {X} z) ≡ false
    drop {X} ψ e = cong (fst ψ) (cong (sq {X}) e ∙
      cong (SqRed⁺ 55 4) (pres1 (snd (SqRed⁺Hom {A = X} 53 2))) ∙ pres1 (snd (SqRed⁺Hom 55 4)))
      ∙ pres1 (snd ψ)

abstract
  projective : (z : fst (H P 53)) → fst signal (coHomFun∙ 53 p z) ≡ false
  projective z = axes (coHomFun∙ 53 p z)
    ∙ cong₂ B._+_ (cong (fst L.χp) (cong (sq {P}) (on-p z))
      ∙ cong (fst L.χ) (Gap.vanishes z) ∙ pres1 (snd L.χ))
      (drop S.χv′ (off iv p (λ _ → refl) z))

  bottom : (z : fst (H (K 48) 53)) → fst signal (coHomFun∙ 53 r z) ≡ false
  bottom z = axes (coHomFun∙ 53 r z) ∙ cong₂ B._+_
    (drop L.χp (off ip r (λ _ → refl) z)) (drop S.χv′ (off iv r (λ _ → refl) z))

  live : fst signal (SqRed⁺ 51 2 ∣ v ∣₂) ≡ true
  live = cong (fst character) (cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM {G = ℤ/2} 59) refl))
    ∙ agrees (SqRed⁺ 55 4 (SqRed⁺ 53 2 (SqRed⁺ 51 2 ∣ ν ∣₂))) ∙ V.v422
