{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ProbeR43Splitting where

-- Restriction to the integral axis is a split surjection on the
-- low columns. A combination which vanishes on that axis already
-- vanishes on the whole product.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous using (→∙Homogeneous≡)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isHomogeneousEM; isConnectedEM)
open import Cubical.Data.Bool using (Bool; false; true)
open import Cubical.Data.List.Base using ([]; _∷_)
open import Cubical.Data.Unit using (tt)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.HITs.SetTruncation using (∣_∣₂)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomHom∙; coHomFun∙; 0ₕ∙; _+ₕ∙_)
open import HopfInvariantOne.Geometry.SteenrodConnecting using (SqRed⁺)
open import AdamsTerms using (H; module At)
open import SuspendedProjectiveClass using (K)

private module R43ColumnSpan where
  -- The low-degree cohomology on the target of the comparison uses
  -- two columns in degree 53 and three in degree 54.
  open import Cubical.Homotopy.Connected using (isConnectedSubtr)
  open import BinarySubspace
  import HopfInvariantOne.Geometry.CofiberCohomologyExact as Exact
  open IsGroupHom

  open import ProbeCalibratedBasis using (Y; q₃; q₅)
  open import ProbeCalibrationClasses using (q₆)
  open import ProbeComparisonProduct using (module Split; _∧c_; below)
  open import SteenrodCoefficient using (module Window)
  import SingleEMBasis

  module Degree53 (P : Subspace (H Y 53)) (a : has P (SqRed⁺ 51 2 ∣ q₃ ∣₂))
      (b : has P ∣ q₅ ∣₂) where
    private
      module F = Exact.Functor ℤ/2 53 using (compose; homotopy)
      module T₁ = Split 53 (27 , refl) {K 53} {K 59}
        (isConnectedSubtr 42 12 (isConnectedEM 53)) (isConnectedSubtr 42 18 (isConnectedEM 59))
        using (D; combine; l; p; q; r)
      module T₂ = Split 53 (27 , refl) {K 51} {T₁.D}
        (isConnectedSubtr 42 10 (isConnectedEM 51))
        (isConnectedSubtr 42 12 (isConnectedEM 53) ∧c isConnectedSubtr 42 18 (isConnectedEM 59))
        using (combine; l; q; r)
      module line0₀ = Window 50 2 using (all; on-point; u)
      module line1₀ = Window 52 0 using (all; on-point; u)
      P0 = pull P (coHomHom∙ 53 q₃)
      P1 = pull P (coHomHom∙ 53 q₅)
      P2 = pull P (coHomHom∙ 53 q₆)
      abstract
        line0 : (x : fst (H (K 51) 53)) → has P (coHomFun∙ 53 q₃ x)
        line0 = line0₀.all (SingleEMBasis.Window.generate 50 2 (48 , refl))
          (has P0) (prop P0) (base P0) (add P0)
          (subst (has P) (sym
             (cong (coHomFun∙ 53 q₃) (sym (line0₀.on-point (2 ∷ []) refl)
                 ∙ transportRefl (SqRed⁺ 51 2 line0₀.u))
               ∙ cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM {G = ℤ/2} 53) refl))) a , tt)

        line1 : (x : fst (H (K 53) 53)) → has P (coHomFun∙ 53 q₅ x)
        line1 = line1₀.all (SingleEMBasis.Window.generate 52 0 (52 , refl))
          (has P1) (prop P1) (base P1) (add P1)
          (subst (has P) (sym
             (cong (coHomFun∙ 53 q₅) (sym (line1₀.on-point ([]) refl)
                 ∙ transportRefl line1₀.u)
               ∙ cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM {G = ℤ/2} 53) refl))) b , tt)

        line2 : (x : fst (H (K 59) 53)) → has P (coHomFun∙ 53 q₆ x)
        line2 x = subst (has P2) (sym (below (K 59) 53 (isConnectedSubtr 55 5 (isConnectedEM 59)) x)) (base P2)

        tail : (w : fst (H T₁.D 53)) → has P (coHomFun∙ 53 T₂.q w)
        tail w = subst (has P) (sym (cong (coHomFun∙ 53 T₂.q) (T₁.combine w)
          ∙ pres· (snd (coHomHom∙ 53 T₂.q)) (coHomFun∙ 53 T₁.p x) (coHomFun∙ 53 T₁.q y)
          ∙ cong₂ _+ₕ∙_ (F.compose T₂.q T₁.p x ∙ F.homotopy _ q₅ (λ _ → refl) x)
                         (F.compose T₂.q T₁.q y ∙ F.homotopy _ q₆ (λ _ → refl) y)))
          (add P _ _ (line1 x) (line2 y))
          where
          x : fst (H (K 53) 53)
          x = coHomFun∙ 53 T₁.l w
          y : fst (H (K 59) 53)
          y = coHomFun∙ 53 T₁.r w

    abstract
      all : (z : fst (H Y 53)) → has P z
      all z = subst (has P) (sym (T₂.combine z))
        (add P _ _ (line0 (coHomFun∙ 53 T₂.l z)) (tail (coHomFun∙ 53 T₂.r z)))

  module Degree54 (P : Subspace (H Y 54)) (c : has P (SqRed⁺ 52 2 (SqRed⁺ 51 1 ∣ q₃ ∣₂)))
      (a : has P (SqRed⁺ 51 3 ∣ q₃ ∣₂))
      (b : has P (SqRed⁺ 53 1 ∣ q₅ ∣₂)) where
    private
      module F = Exact.Functor ℤ/2 54 using (compose; homotopy)
      module T₁ = Split 54 (26 , refl) {K 53} {K 59}
        (isConnectedSubtr 42 12 (isConnectedEM 53)) (isConnectedSubtr 42 18 (isConnectedEM 59))
        using (D; combine; l; p; q; r)
      module T₂ = Split 54 (26 , refl) {K 51} {T₁.D}
        (isConnectedSubtr 42 10 (isConnectedEM 51))
        (isConnectedSubtr 42 12 (isConnectedEM 53) ∧c isConnectedSubtr 42 18 (isConnectedEM 59))
        using (combine; l; q; r)
      module line0₀ = Window 50 3 using (all; on-point; u)
      module line1₀ = Window 52 1 using (all; on-point; u)
      P0 = pull P (coHomHom∙ 54 q₃)
      P1 = pull P (coHomHom∙ 54 q₅)
      P2 = pull P (coHomHom∙ 54 q₆)
      abstract
        line0 : (x : fst (H (K 51) 54)) → has P (coHomFun∙ 54 q₃ x)
        line0 = line0₀.all (SingleEMBasis.Window.generate 50 3 (47 , refl))
          (has P0) (prop P0) (base P0) (add P0)
          (subst (has P) (sym
             (cong (coHomFun∙ 54 q₃) (sym (line0₀.on-point (2 ∷ 1 ∷ []) refl)
                 ∙ transportRefl (SqRed⁺ 52 2 (SqRed⁺ 51 1 line0₀.u)))
               ∙ cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM {G = ℤ/2} 54) refl))) c ,
           subst (has P) (sym
             (cong (coHomFun∙ 54 q₃) (sym (line0₀.on-point (3 ∷ []) refl)
                 ∙ transportRefl (SqRed⁺ 51 3 line0₀.u))
               ∙ cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM {G = ℤ/2} 54) refl))) a , tt)

        line1 : (x : fst (H (K 53) 54)) → has P (coHomFun∙ 54 q₅ x)
        line1 = line1₀.all (SingleEMBasis.Window.generate 52 1 (51 , refl))
          (has P1) (prop P1) (base P1) (add P1)
          (subst (has P) (sym
             (cong (coHomFun∙ 54 q₅) (sym (line1₀.on-point (1 ∷ []) refl)
                 ∙ transportRefl (SqRed⁺ 53 1 line1₀.u))
               ∙ cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM {G = ℤ/2} 54) refl))) b , tt)

        line2 : (x : fst (H (K 59) 54)) → has P (coHomFun∙ 54 q₆ x)
        line2 x = subst (has P2) (sym (below (K 59) 54 (isConnectedSubtr 56 4 (isConnectedEM 59)) x)) (base P2)

        tail : (w : fst (H T₁.D 54)) → has P (coHomFun∙ 54 T₂.q w)
        tail w = subst (has P) (sym (cong (coHomFun∙ 54 T₂.q) (T₁.combine w)
          ∙ pres· (snd (coHomHom∙ 54 T₂.q)) (coHomFun∙ 54 T₁.p x) (coHomFun∙ 54 T₁.q y)
          ∙ cong₂ _+ₕ∙_ (F.compose T₂.q T₁.p x ∙ F.homotopy _ q₅ (λ _ → refl) x)
                         (F.compose T₂.q T₁.q y ∙ F.homotopy _ q₆ (λ _ → refl) y)))
          (add P _ _ (line1 x) (line2 y))
          where
          x : fst (H (K 53) 54)
          x = coHomFun∙ 54 T₁.l w
          y : fst (H (K 59) 54)
          y = coHomFun∙ 54 T₁.r w

    abstract
      all : (z : fst (H Y 54)) → has P z
      all z = subst (has P) (sym (T₂.combine z))
        (add P _ _ (line0 (coHomFun∙ 54 T₂.l z)) (tail (coHomFun∙ 54 T₂.r z)))

private module R43IntegralReadings where
  -- Dual functionals for the two low-dimensional integral columns.
  -- Pullback by the Bockstein appends Sq¹, giving four distinct
  -- admissible words, two in each degree.
  open IsGroupHom

  open import TowerProbeComparison using (module I)
  open import SteenrodOnClasses using (first-word)
  open import ProbeComparisonEntries using (ι)
  open import HopfInvariantOne.Algebra.AdmissibleWords using (Word)
  open import SteenrodCoefficient using (module Window)
  import IntegralFirstSquare
  import SingleEMBasis

  private
    module F = At (K 46) using (module R)
    module B = IntegralFirstSquare.Degree 44 using (reads; β)
    abstract
      reads : ∣ I.s ∘∙ B.β ∣₂ ≡ SqRed⁺ 46 1 (ι 46)
      reads = B.reads ∙ F.R.faithful 47 _ _
        (first-word {X = K 46} {n = 46} (ι 46) ∙ sym (F.R.square 46 1 (ι 46)))

  module Degree53 where
    module A = Window 45 7 using (module Read; Acts; Test; extend)
    private
      module S = SingleEMBasis.Window 45 7 (38 , refl) using (extend)
      abstract
        x : coHomFun∙ 53 B.β (SqRed⁺ 47 6 ∣ I.s ∣₂) ≡ (SqRed⁺ 47 6 (SqRed⁺ 46 1 (ι 46)))
        x = cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM {G = ℤ/2} 53) refl)
          ∙ cong (λ z → (SqRed⁺ 47 6 z)) reads
        y : coHomFun∙ 53 B.β (SqRed⁺ 49 4 (SqRed⁺ 47 2 ∣ I.s ∣₂)) ≡ (SqRed⁺ 49 4 (SqRed⁺ 47 2 (SqRed⁺ 46 1 (ι 46))))
        y = cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM {G = ℤ/2} 53) refl)
          ∙ cong (λ z → (SqRed⁺ 49 4 (SqRed⁺ 47 2 z))) reads
    module Read (weight : Word → Bool) where
      private
        c : Σ[ χ ∈ A.Test ] A.Acts χ weight
        c = A.extend S.extend weight
        module J = A.Read (fst c) weight (snd c) using (compute; project)
      test = compGroupHom (coHomHom∙ 53 B.β) (fst c)
      abstract
        first : fst test (SqRed⁺ 47 6 ∣ I.s ∣₂) ≡ weight (6 ∷ 1 ∷ [])
        first = cong (fst (fst c)) (x ∙ sym (transportRefl (SqRed⁺ 47 6 (SqRed⁺ 46 1 (ι 46)))))
          ∙ J.project (6 ∷ 1 ∷ []) refl ∙ J.compute 2 (6 ∷ 1 ∷ []) tt ∙ SteenrodCoefficient.B.+IdR _
        second : fst test (SqRed⁺ 49 4 (SqRed⁺ 47 2 ∣ I.s ∣₂)) ≡ weight (4 ∷ 2 ∷ 1 ∷ [])
        second = cong (fst (fst c)) (y ∙ sym (transportRefl (SqRed⁺ 49 4 (SqRed⁺ 47 2 (SqRed⁺ 46 1 (ι 46))))))
          ∙ J.project (4 ∷ 2 ∷ 1 ∷ []) refl ∙ J.compute 2 (4 ∷ 2 ∷ 1 ∷ []) tt ∙ SteenrodCoefficient.B.+IdR _
    private
      l r : Word → Bool
      l (6 ∷ 1 ∷ []) = true
      l _ = false
      r (4 ∷ 2 ∷ 1 ∷ []) = true
      r _ = false
    module Left = Read l
    module Right = Read r

  module Degree54 where
    module A = Window 45 8 using (module Read; Acts; Test; extend)
    private
      module S = SingleEMBasis.Window 45 8 (37 , refl) using (extend)
      abstract
        x : coHomFun∙ 54 B.β (SqRed⁺ 47 7 ∣ I.s ∣₂) ≡ (SqRed⁺ 47 7 (SqRed⁺ 46 1 (ι 46)))
        x = cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM {G = ℤ/2} 54) refl)
          ∙ cong (λ z → (SqRed⁺ 47 7 z)) reads
        y : coHomFun∙ 54 B.β (SqRed⁺ 49 5 (SqRed⁺ 47 2 ∣ I.s ∣₂)) ≡ (SqRed⁺ 49 5 (SqRed⁺ 47 2 (SqRed⁺ 46 1 (ι 46))))
        y = cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM {G = ℤ/2} 54) refl)
          ∙ cong (λ z → (SqRed⁺ 49 5 (SqRed⁺ 47 2 z))) reads
    module Read (weight : Word → Bool) where
      private
        c : Σ[ χ ∈ A.Test ] A.Acts χ weight
        c = A.extend S.extend weight
        module J = A.Read (fst c) weight (snd c) using (compute; project)
      test = compGroupHom (coHomHom∙ 54 B.β) (fst c)
      abstract
        first : fst test (SqRed⁺ 47 7 ∣ I.s ∣₂) ≡ weight (7 ∷ 1 ∷ [])
        first = cong (fst (fst c)) (x ∙ sym (transportRefl (SqRed⁺ 47 7 (SqRed⁺ 46 1 (ι 46)))))
          ∙ J.project (7 ∷ 1 ∷ []) refl ∙ J.compute 2 (7 ∷ 1 ∷ []) tt ∙ SteenrodCoefficient.B.+IdR _
        second : fst test (SqRed⁺ 49 5 (SqRed⁺ 47 2 ∣ I.s ∣₂)) ≡ weight (5 ∷ 2 ∷ 1 ∷ [])
        second = cong (fst (fst c)) (y ∙ sym (transportRefl (SqRed⁺ 49 5 (SqRed⁺ 47 2 (SqRed⁺ 46 1 (ι 46))))))
          ∙ J.project (5 ∷ 2 ∷ 1 ∷ []) refl ∙ J.compute 2 (5 ∷ 2 ∷ 1 ∷ []) tt ∙ SteenrodCoefficient.B.+IdR _
    private
      l r : Word → Bool
      l (7 ∷ 1 ∷ []) = true
      l _ = false
      r (5 ∷ 2 ∷ 1 ∷ []) = true
      r _ = false
    module Left = Read l
    module Right = Read r

open import BinarySubspace
open IsGroupHom

open import ProbeR43Letters
open import ProbeCalibratedBasis using (Y; top)
open import TowerProbeComparison using (module I)
import BinarySectionPair

import R43IntegralSpan

module Degree53 where
  private
    module V = R43IntegralReadings.Degree53 using (module Left; module Right)
    module A = BinarySectionPair.Along (At.red-two Y 53) (letters 53) (restrict 53)
      a b V.Left.test V.Right.test
      (cong (fst V.Left.test) first ∙ V.Left.first)
      (cong (fst V.Left.test) second ∙ V.Left.second)
      (cong (fst V.Right.test) first ∙ V.Right.first)
      (cong (fst V.Right.test) second ∙ V.Right.second)
      using (fixes₁; fixes₂; kernel; lifts₁; lifts₂; s; source; target)
    module T₀ = R43IntegralSpan.Degree53 A.target
      (subst (has A.target) first A.lifts₁) (subst (has A.target) second A.lifts₂) using (all)
    module S₀ = R43ColumnSpan.Degree53 A.source A.fixes₁ A.fixes₂ using (all)

  abstract
    lift-back : AbGroupHom (H I.Z 53) (H Y 53)
    lift-back = A.s
    retract : (x : fst (H I.Z 53)) → fst (along 53) (fst lift-back x) ≡ x
    retract = T₀.all
    kernel : (y : fst (H Y 53)) → fst (along 53) y ≡ 0ₕ∙ 53 →
      fst (letters 53) y ≡ 0ₕ∙ 53
    kernel = A.kernel S₀.all

module Degree54 where
  private
    module V = R43IntegralReadings.Degree54 using (module Left; module Right)
    module A = BinarySectionPair.Along (At.red-two Y 54) (letters 54) (restrict 54)
      a′ b′ V.Left.test V.Right.test
      (cong (fst V.Left.test) first′ ∙ V.Left.first)
      (cong (fst V.Left.test) second′ ∙ V.Left.second)
      (cong (fst V.Right.test) first′ ∙ V.Right.first)
      (cong (fst V.Right.test) second′ ∙ V.Right.second)
      using (fixes-zero; fixes₁; fixes₂; kernel; lifts₁; lifts₂; s; source; target)
    module T₀ = R43IntegralSpan.Degree54 A.target
      (subst (has A.target) first′ A.lifts₁) (subst (has A.target) second′ A.lifts₂) using (all)
    module S₀ = R43ColumnSpan.Degree54 A.source (A.fixes-zero top drop) A.fixes₁ A.fixes₂ using (all)

  abstract
    lift-back : AbGroupHom (H I.Z 54) (H Y 54)
    lift-back = A.s
    retract : (x : fst (H I.Z 54)) → fst (along 54) (fst lift-back x) ≡ x
    retract = T₀.all
    kernel : (y : fst (H Y 54)) → fst (along 54) y ≡ 0ₕ∙ 54 →
      fst (letters 54) y ≡ 0ₕ∙ 54
    kernel = A.kernel S₀.all
