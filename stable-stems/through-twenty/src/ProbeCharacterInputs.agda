{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module ProbeCharacterInputs where

-- Instantiate the comparisons on the projective and Eilenberg–Mac Lane
-- coordinates using the admissible Steenrod bases.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Bool using (false)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import SuspendedProjectiveClass using (K)

private module ProbeCoordinateTest where
  -- One auxiliary projective test. Integral lifts make it a test on the
  -- universal fibre, and all odd-dimensional corrections vanish.

  open import Cubical.Foundations.Pointed.Homogeneous using (→∙Homogeneous≡)
  open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
  open import Cubical.HITs.SetTruncation using (∣_∣₂)
  open import Cubical.Homotopy.EilenbergMacLane.Properties using (isHomogeneousEM)
  open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomFun∙; 0ₕ∙)
  open import HopfInvariantOne.Geometry.SteenrodConnecting using (SqRed⁺)
  open import AdamsTerms using (H)
  open import ProbeCharacter using (χ; map; module B; module Read)
  open import ProbeSecondaryClass using (module I; module J₀; left; right; Family; q)
  import ProbeAdem
  import ProbeSecondaryRead
  open IsGroupHom

  module On (Y : Pointed₀) (test : χ Y)
    (gap48 : (y : fst (H Y 48)) → y ≡ 0ₕ∙ 48) (gap50 : (y : fst (H Y 50)) → y ≡ 0ₕ∙ 50)
    (gap52 : (y : fst (H Y 52)) → y ≡ 0ₕ∙ 52) (gap54 : (y : fst (H Y 54)) → y ≡ 0ₕ∙ 54)
    (c : fst (H Y 47)) (a : Y →∙ I.Z) (b : Y →∙ J₀.Z)
    (pa : ∣ I.s ∘∙ a ∣₂ ≡ c) (pb : ∣ J₀.s ∘∙ b ∣₂ ≡ SqRed⁺ 47 4 c) where

    private
      module A = ProbeAdem.Comparison.Pair Y c (gap48 _) (gap50 _) using (four; six; sixth)
      module V = ProbeSecondaryRead.On c a b pa pb using (joint; test; zero)
      module M = Read a test using (fifth; fourth; seventh)
      module N = Read V.joint test using (along)

    whole = map V.joint test
    χ₄₇ = map a test
    χ₅₁ = map b test

    abstract
      eliminates : (s : Family) → fst whole (fst (snd s)) ≡ false
      eliminates s = cong (fst test) (V.test gap54 s) ∙ pres1 (snd test)

      cancels : (t : fst (H (K 51) 59)) → fst whole (coHomFun∙ 59 q t) ≡ false
      cancels t = cong (fst test) (V.zero t) ∙ pres1 (snd test)

      low : (t : fst (H I.Z 59)) → fst whole (coHomFun∙ 59 right t) ≡ fst χ₄₇ t
      low = N.along right a (λ _ → refl)

      high : (t : fst (H J₀.Z 59)) → fst whole (coHomFun∙ 59 left t) ≡ fst χ₅₁ t
      high = N.along left b (λ _ → refl)

      eight : fst χ₅₁ (SqRed⁺ 51 8 ∣ J₀.s ∣₂) ≡ fst test (SqRed⁺ 51 8 (SqRed⁺ 47 4 c))
      eight = cong (fst test) (same ∙ cong (λ z → (SqRed⁺ 51 8 z)) pb)
        where
        same : coHomFun∙ {G = ℤ/2} 59 b (SqRed⁺ 51 8 ∣ J₀.s ∣₂) ≡ (SqRed⁺ 51 8 ∣ J₀.s ∘∙ b ∣₂)
        same = cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM {G = ℤ/2} 59) refl)

      six-two : fst χ₅₁ (SqRed⁺ 53 6 (SqRed⁺ 51 2 ∣ J₀.s ∣₂)) ≡ fst test (SqRed⁺ 49 10 (SqRed⁺ 47 2 c))
      six-two = cong (fst test) (same ∙ cong (λ z → (SqRed⁺ 53 6 (SqRed⁺ 51 2 z))) pb ∙ A.sixth)
        where
        same : coHomFun∙ {G = ℤ/2} 59 b (SqRed⁺ 53 6 (SqRed⁺ 51 2 ∣ J₀.s ∣₂)) ≡ (SqRed⁺ 53 6 (SqRed⁺ 51 2 ∣ J₀.s ∘∙ b ∣₂))
        same = cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM {G = ℤ/2} 59) refl)

      six : fst χ₄₇ (SqRed⁺ 53 6 (SqRed⁺ 49 4 (SqRed⁺ 47 2 ∣ I.s ∣₂))) ≡ fst test (0ₕ∙ 59)
      six = cong (fst test) (same ∙ cong (λ z → (SqRed⁺ 53 6 (SqRed⁺ 49 4 (SqRed⁺ 47 2 z)))) pa ∙ A.six)
        where
        same : coHomFun∙ {G = ℤ/2} 59 a (SqRed⁺ 53 6 (SqRed⁺ 49 4 (SqRed⁺ 47 2 ∣ I.s ∣₂))) ≡ (SqRed⁺ 53 6 (SqRed⁺ 49 4 (SqRed⁺ 47 2 ∣ I.s ∘∙ a ∣₂)))
        same = cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM {G = ℤ/2} 59) refl)

      four : fst χ₄₇ (SqRed⁺ 55 4 (SqRed⁺ 53 2 (SqRed⁺ 49 4 (SqRed⁺ 47 2 ∣ I.s ∣₂)))) ≡ fst test (SqRed⁺ 49 10 (SqRed⁺ 47 2 c))
      four = cong (fst test) (same ∙ cong (λ z → (SqRed⁺ 55 4 (SqRed⁺ 53 2 (SqRed⁺ 49 4 (SqRed⁺ 47 2 z))))) pa ∙ A.four)
        where
        same : coHomFun∙ {G = ℤ/2} 59 a (SqRed⁺ 55 4 (SqRed⁺ 53 2 (SqRed⁺ 49 4 (SqRed⁺ 47 2 ∣ I.s ∣₂)))) ≡ (SqRed⁺ 55 4 (SqRed⁺ 53 2 (SqRed⁺ 49 4 (SqRed⁺ 47 2 ∣ I.s ∘∙ a ∣₂))))
        same = cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM {G = ℤ/2} 59) refl)

      twelve : fst χ₄₇ (SqRed⁺ 47 12 ∣ I.s ∣₂) ≡ fst test (SqRed⁺ 47 12 c)
      twelve = cong (fst test) (same ∙ cong (λ z → (SqRed⁺ 47 12 z)) pa)
        where
        same : coHomFun∙ {G = ℤ/2} 59 a (SqRed⁺ 47 12 ∣ I.s ∣₂) ≡ (SqRed⁺ 47 12 ∣ I.s ∘∙ a ∣₂)
        same = cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM {G = ℤ/2} 59) refl)

      fourth : (z : fst (H I.Z 52)) → fst χ₄₇ (SqRed⁺ 55 4 (SqRed⁺ 53 2 (SqRed⁺ 52 1 z))) ≡ false
      fourth z = M.fourth z (gap52 _)

      fifth : (z : fst (H I.Z 53)) → fst χ₄₇ (SqRed⁺ 54 5 (SqRed⁺ 53 1 z)) ≡ false
      fifth z = M.fifth z (gap54 _)

      seventh : (z : fst (H I.Z 52)) → fst χ₄₇ (SqRed⁺ 52 7 z) ≡ false
      seventh z = M.seventh z (gap52 _)

open import Cubical.Data.List.Base using ([]; _∷_)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Sum.Base using (inl; inr)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInjective)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.EilenbergMacLane.Base using (hLevelEM)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isConnectedEM)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomHom∙; coHomFun∙; 0ₕ∙)
open import HopfInvariantOne.Geometry.SteenrodConnecting using (SqRed⁺; SqRed⁺Hom)
open import AdamsTerms using (H; module At)
open import ProbeCharacter using (module B)
open import ProbeCharacterConditions using (Projective; Second; Integral)
open import ProbeComparisonRanks using (Line; one)
open import ProbeComparisonColumns using (j)
open import ProbeComparisonEntries using (jv; jr; misses; r-column; v-column)
open import ProbeSecondaryClass using (top; module I)
open import TowerProbeComparison using (Y; q)
open import SteenrodOnClasses using (first-word)
open import SingleEMBasis using (module Window)
open import ProjectiveOverlap using (clear)
open import TowerProbeTests using (module FirstTest)
import ProbeMiddleAxis as Middle
module Test = ProbeCoordinateTest
import TowerProbeLines as P
import TowerProbeSecond as V
import TowerProbeLowWords as Low
import ProbeComparisonLow
import ProbeAdem
import IntegralFirstSquare
open ST using (∣_∣₂)
open IsGroupHom

private
  module A = At (K 51)
  module E = IntegralFirstSquare.Degree 48 using (reads; β)
  module J = At (K 50) using (module R)
  module Q = ProbeComparisonLow.With (Window.generate 50 2 (48 , refl)) (Window.generate 50 3 (47 , refl))
    (Window.generate 52 1 (51 , refl)) (Window.generate 52 0 (52 , refl))
    Low.r53 Low.r54 Low.v53 Low.v54 (ProbeAdem.Front.first (K 48) Low.u48)
    q jr jv misses v-column r-column using (kernel; mono)

  abstract
    fourth : (z : fst (H (K 51) 52)) →
      fst V.χv′ (SqRed⁺ 55 4 (SqRed⁺ 53 2 (SqRed⁺ 52 1 z))) ≡ false
    fourth z = T.rec (B.is-set _ _) (λ
      { (inl e) → cong (fst V.χv′) (cong (SqRed⁺ 55 4)
          (cong (SqRed⁺ 53 2) (cong (SqRed⁺ 52 1) e ∙ pres1 (snd (SqRed⁺Hom {A = K 51} 52 1)))
            ∙ pres1 (snd (SqRed⁺Hom {A = K 51} 53 2)))
          ∙ pres1 (snd (SqRed⁺Hom {A = K 51} 55 4))) ∙ pres1 (snd V.χv′)
      ; (inr e) → cong (λ z → fst V.χv′ (SqRed⁺ 55 4 (SqRed⁺ 53 2 (SqRed⁺ 52 1 z)))) e
          ∙ V.direct 5 (4 ∷ 4 ∷ 2 ∷ 1 ∷ 1 ∷ [])
            (SqRed⁺ 59 4 (SqRed⁺ 55 4 (SqRed⁺ 53 2 (SqRed⁺ 52 1 (SqRed⁺ 51 1 V.u)))))
            (A.R.word-agrees 51 (4 ∷ 4 ∷ 2 ∷ 1 ∷ 1 ∷ []) V.u) tt })
      (one (Window.generate 50 1 (49 , refl)) z)

    seventh : (z : fst (H (K 51) 52)) → fst V.χv′ (SqRed⁺ 52 7 z) ≡ false
    seventh z = T.rec (B.is-set _ _) (λ
      { (inl e) → cong (fst V.χv′) (cong (SqRed⁺ 52 7) e ∙ pres1 (snd (SqRed⁺Hom {A = K 51} 52 7)))
         ∙ pres1 (snd V.χv′)
      ; (inr e) → cong (λ z → fst V.χv′ (SqRed⁺ 52 7 z)) e ∙ V.read71 })
      (one (Window.generate 50 1 (49 , refl)) z)

abstract
  middle : T.∥ Middle.Integral ∥₁
  middle = Middle.exists (E.β , E.reads ∙ J.R.faithful 51 _ _
    (first-word {X = K 50} {n = 50} Middle.ι ∙ sym (J.R.square 50 1 Middle.ι)))

  projective : Projective P.χp
  projective = P.gap52 , P.gap54 , P.read8 , P.read62 , P.read44

  second : Second V.χv′
  second = V.read8 , V.read62 , V.read422 , V.read431 , fourth , V.fifth , seventh

  low : isInjective (coHomHom∙ {G = ℤ/2} 53 q)
  low = Q.mono

  high : (x : fst (H Y 54)) → coHomFun∙ 54 q x ≡ 0ₕ∙ 54 → Line (coHomFun∙ 54 j top) x
  high = Q.kernel

private

  abstract
    gap₁48 : (x : fst (H FirstTest.X 48)) → x ≡ 0ₕ∙ 48
    gap₁48 = ST.elim (λ _ → ST.isSetPathImplicit) λ f → T.rec (ST.squash₂ _ _) (cong ∣_∣₂)
      (clear 39 4 (K 48) (isConnectedEM 48) (hLevelEM ℤ/2 48) f)
    gap₁50 : (x : fst (H FirstTest.X 50)) → x ≡ 0ₕ∙ 50
    gap₁50 = ST.elim (λ _ → ST.isSetPathImplicit) λ f → T.rec (ST.squash₂ _ _) (cong ∣_∣₂)
      (clear 39 5 (K 50) (isConnectedEM 50) (hLevelEM ℤ/2 50) f)
    gap₁52 : (x : fst (H FirstTest.X 52)) → x ≡ 0ₕ∙ 52
    gap₁52 = ST.elim (λ _ → ST.isSetPathImplicit) λ f → T.rec (ST.squash₂ _ _) (cong ∣_∣₂)
      (clear 39 6 (K 52) (isConnectedEM 52) (hLevelEM ℤ/2 52) f)
    gap₁54 : (x : fst (H FirstTest.X 54)) → x ≡ 0ₕ∙ 54
    gap₁54 = ST.elim (λ _ → ST.isSetPathImplicit) λ f → T.rec (ST.squash₂ _ _) (cong ∣_∣₂)
      (clear 39 7 (K 54) (isConnectedEM 54) (hLevelEM ℤ/2 54) f)

module Given (l : FirstTest.Pairing) where
  private
    module L = Test.On FirstTest.X FirstTest.test gap₁48 gap₁50 gap₁52 gap₁54 FirstTest.c
      (fst l) (fst (snd l)) (fst (snd (snd l))) (snd (snd (snd l)))

  i = L.χ₄₇
  whole = L.whole

  abstract
    integral : Integral i whole
    integral = L.eliminates , L.cancels , L.low ,
      (L.high (SqRed⁺ 51 8 ∣ ProbeSecondaryClass.J₀.s ∣₂) ∙ L.eight ∙ FirstTest.read84) ,
      (L.high (SqRed⁺ 53 6 (SqRed⁺ 51 2 ∣ ProbeSecondaryClass.J₀.s ∣₂)) ∙ L.six-two ∙ FirstTest.read102) ,
      (L.six ∙ pres1 (snd FirstTest.test)) , (L.four ∙ FirstTest.read102) , (L.twelve ∙ FirstTest.read12) ,
      L.fourth , L.fifth , L.seventh
