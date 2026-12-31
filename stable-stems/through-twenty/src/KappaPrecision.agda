{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module KappaPrecision where

-- Stabilization on every coordinate of the fourteenth diagonal
-- through S¹⁵. The C₄ direction at S⁷ hits κ. At S⁸ the
-- octonionic summand supplies σ². These generators persist upstairs.
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Univalence using (hPropExt)

import Cubical.Data.Empty as Empty
open import Cubical.Data.Fin.Base using (fzero; fone)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Nat.Base using (ℕ; suc; _+_; _·_) renaming (zero to zeroℕ)
open import Cubical.Data.Nat.Order using (_≤_; isProp≤; Dichotomyℕ)
open import Cubical.Data.Sum as Sum using (_⊎_; inl; inr; isProp⊎)
open import Cubical.Relation.Nullary using (¬_)

import Cubical.HITs.PropositionalTruncation as PT
open import Cubical.HITs.SetTruncation as ST using (∣_∣₂)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.Homotopy.Group.Base using (π'-comm)

open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.MorphismProperties using (GroupEquiv→GroupHom)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupHom; GroupEquiv; isInKer)
open import Cubical.Algebra.Group.Properties using (module GroupTheory)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)

open import ChosenCharts using (C)
open import LowProducts using (ν)
import SpectrumCharts as Spectrum
open import StableSecond using (second-stem-at-one; eta-square-map)
open import StableStems.Third using (third-stem)
open import StableStems.Vanishing using (fifth-stem)
open import StemSeven.Cyclic120 using (module Chart)
open import StemSeven.TorsionTransfer using (module Torsion)
open import StemThree.TwoPrimaryReadout using (multiply)
open import SuspendedClasses using (up∙; compose)
import SuspendedExtensionFactor as Extension
open import SuspensionComposition using (iterate) renaming (S to sphere)
open import Cubical.Homotopy.Group.SuspensionMap using (suspMapπ'Hom)
open import ThreeByThree using (send; Period)

import EightFourChart as Shape
import FifteenSquareMark as Last
import FourteenBinary as StableProof
import FourteenFromNine
import FourteenHopfChoice as HopfRead
import FourteenNuTorsion
open import FourteenOctonionKernel using (σ²₉) renaming (injective to seven-injective)
import FourteenSpectrumMarks as Marks
open import FourteenStable using (κ; σ²)
open import FourteenthCorrection using (A₁₃; killed)
open import FourteenthDescent using (Stable; A₉)
import FourteenthHopfAxis as Hopf
open import FourteenthOctonion using (A₇; from-seven; top) renaming (post to by-σ; mark to square-mark)
import FourteenthUpper
open import FourteenthLifts using (module Thirteen)
open import FourteenTopAxes using (A₁₄; A₁₅; E₁₃; E₁₄; E₁₅)
import FourteenUpperComplete as Upper
open import KappaMoore using (module Cell; module Correction)
open import KappaSeven using (κ₇; Represents; module Lifted)
import KappaStabilization
open import NineBinaryChart using (compare)
import NuEightAction
import OctonionicSplitting as Oct
open import SevenBinaryBound as Binary using (include)
open import SevenBinaryChart using (first)
import SevenBinaryHopf
import SevenRestriction as Restriction
import SevenTernaryMark
import TodaSuspendedPeriod

open IsGroupHom

open import KappaAxesMark
-- A proposition preserved by each suspension is determined by the
-- last failure and the immediately following success.
module Threshold (Same : ℕ → Type₀) (prop : (k : ℕ) → isProp (Same k))
  (step : (k : ℕ) → Same k → Same (suc k)) where
  private
    up : (k r : ℕ) → Same k → Same (r + k)
    up k zeroℕ p = p
    up k (suc r) p = step (r + k) (up k r p)

    later : (k l : ℕ) → k ≤ l → Same k → Same l
    later k l (r , q) p = subst Same q (up k r p)

  abstract
    exact : (r : ℕ) → ¬ Same r → Same (suc r) → (k : ℕ) → Same k ≡ (suc r ≤ k)
    exact r no yes k = hPropExt (prop k) isProp≤
      (λ p → Sum.rec (λ t → Empty.rec (no (later k r t p))) (λ t → t) (Dichotomyℕ k r))
      (λ t → later (suc r) k t yes)

-- On S¹³ the two bracket values still differ by the nonzero
-- Whitehead kernel element. One more suspension identifies them.
module Ambiguity where
  open KappaStabilization.Indeterminacy using (νζ; axis; other; Cases; exact)
  to-nine = iterate 20 6 2
  to-thirteen = iterate 20 6 6
  to-fourteen = iterate 20 6 7
  Same : ℕ → Type₀
  Same k = fst (iterate 20 6 k) κ₇ ≡ fst (iterate 20 6 k) other

  private
    module T = GroupStr (snd A₁₃)
    module V = GroupStr (snd A₁₄)
    module Decision = Threshold Same (λ _ → ST.squash₂ _ _)
      (λ k → cong (fst (suspMapπ'Hom {A = sphere (k + 6)} (k + 20))))

  abstract
    nine : fst to-nine νζ ≡ pos 8 ℤ[ A₉ ]· σ²₉
    nine = cong (fst to-nine) (axis ∙ multiply A₇ Hopf.axis 4 3
      ∙ sym (homPresℤ· include first (pos 4))) ∙ sym compare

    thirteen : fst to-thirteen νζ ≡ Upper.Q₁₃.w
    thirteen = cong (fst (iterate 22 8 4)) nine
      ∙ homPresℤ· (iterate 22 8 4) σ²₉ (pos 8) ∙ Upper.eight-σ²

    whitehead : fst to-thirteen νζ ≡ ∣ Thirteen.J.W.w ∘∙ eta-square-map 21 ∣₂
    whitehead = thirteen ∙ cong (fst Thirteen.Current.attaching) (second-stem-at-one 21)

    fourteen : isInKer to-fourteen νζ
    fourteen = cong (fst E₁₃) thirteen ∙ Upper.Q₁₃.killed

    apart : ¬ (fst to-thirteen κ₇ ≡ fst to-thirteen other)
    apart p = Upper.thirteen-live (sym thirteen ∙ GroupTheory.·CancelL A₁₃ (fst to-thirteen κ₇)
      (sym (pres· (snd to-thirteen) κ₇ νζ) ∙ sym p ∙ sym (T.·IdR _)))

    threshold : (k : ℕ) → Same k ≡ (7 ≤ k)
    threshold = Decision.exact 6 apart (sym (pres· (snd to-fourteen) κ₇ νζ
      ∙ cong (fst to-fourteen κ₇ V.·_) fourteen ∙ V.·IdR _))

    injective : (x y : fst A₇) → Represents Lifted.β x → Represents Lifted.β y →
      fst to-thirteen x ≡ fst to-thirteen y → x ≡ y
    injective x y a b p = by (transport (exact x) a) (transport (exact y) b)
      where
      by : Cases x → Cases y → x ≡ y
      by (inl q) (inl r) = sym q ∙ r
      by (inr q) (inr r) = sym q ∙ r
      by (inl q) (inr r) = Empty.rec (apart (cong (fst to-thirteen) q ∙ p ∙ cong (fst to-thirteen) (sym r)))
      by (inr q) (inl r) = Empty.rec (apart (cong (fst to-thirteen) r ∙ sym p ∙ cong (fst to-thirteen) (sym q)))

    same : (x : fst A₇) → Represents Lifted.β x → fst to-fourteen x ≡ fst to-fourteen κ₇
    same x a = by (transport (exact x) a)
      where
      by : Cases x → fst to-fourteen x ≡ fst to-fourteen κ₇
      by (inl p) = cong (fst to-fourteen) (sym p)
      by (inr p) = cong (fst to-fourteen) (sym p) ∙ pres· (snd to-fourteen) κ₇ νζ
        ∙ cong (fst to-fourteen κ₇ V.·_) fourteen ∙ V.·IdR _

-- By S¹⁵ the orientation disappears too. Each preimage of κ is
-- an involution, since one is and they differ by a binary kernel.
module Orientation where
  private
    module A = GroupStr (snd A₁₅)
    module V = GroupStr (snd A₇) using (inv)
    module S = GroupStr (snd Stable)
    twice = Torsion.scale A₁₅ (π'-comm 27 {A = S₊∙ 15}) 2
    axis = GroupEquiv→GroupHom Upper.twenty-nine-fifteen
    u = fst axis (fzero , fone)
    abstract
      value : fst E₁₅ u ≡ κ
      value = PT.rec (S.is-set _ _) Marked.Kappa.fifteen FourteenFromNine.exists

      kernel : (x : fst A₁₅) → isInKer E₁₅ x → Period 2 A₁₅ x
      kernel x t = Sum.rec
        (λ p → cong (fst twice) p ∙ pres1 (snd twice))
        (λ p → cong (fst twice) p ∙ Last.twice-square)
        (Last.At.kernel Upper.fifteen-live x t)

  to-fifteen = iterate 20 6 8

  abstract
    period : (x : fst A₁₅) → fst E₁₅ x ≡ κ → Period 2 A₁₅ x
    period x p = cong (fst twice) (sym (sym (A.·Assoc x (A.inv u) u)
      ∙ cong (x A.·_) (A.·InvL u) ∙ A.·IdR x))
      ∙ pres· (snd twice) (x A.· A.inv u) u
      ∙ cong₂ A._·_ (kernel _ (pres· (snd E₁₅) x (A.inv u)
        ∙ cong₂ S._·_ p (presinv (snd E₁₅) u ∙ cong S.inv value) ∙ S.·InvR κ))
        (send {n = 2} axis (fzero , fone) refl)
      ∙ A.·IdR _

    forget : (x : fst A₇) → Represents Lifted.β x →
      fst to-fifteen (V.inv x) ≡ fst to-fifteen κ₇
    forget x p = presinv (snd to-fifteen) x
      ∙ GroupTheory.·CancelL A₁₅ z (A.·InvR z
        ∙ sym (cong (z A.·_) (sym (A.·IdR z)) ∙ period z (KappaStabilization.all-values x p)))
      ∙ cong (fst E₁₄) (Ambiguity.same x p)
      where
      z : fst A₁₅
      z = fst to-fifteen x

-- The bracket has no odd part. Eightfold postcomposition turns
-- ν₇ into a class of order three. Sliding 4 across this class
-- kills the middle letter and the two variation terms vanish.
module Order where
  private
    open Cell using (M; d; q; α)
    module V = GroupStr (snd A₇)
    module I = KappaStabilization.Indeterminacy
    four = Torsion.scale Binary.Binary Binary.comm 4

    abstract
      middle : ∣ Correction.four ∘∙ α ∣₂ ≡ ∣ const∙ _ _ ∣₂
      middle = PT.rec (ST.squash₂ _ _) (λ t → cong ∣_∣₂
        (Correction.triangle ∙ cong (_∘∙ q) t ∙ constantPointed≡ (const∙ _ _ ∘∙ q) refl)) Lifted.end-null

      location : fst include (fst four first) ≡ I.νζ
      location = homPresℤ· include first (pos 4)
        ∙ sym (multiply A₇ Hopf.axis 4 3) ∙ sym I.axis

      live : ¬ isInKer four first
      live t = I.nonzero (sym location ∙ cong fst t)

    module Compare = Shape.Compare four Binary.small first live using (cases)

    module At (β : S₊∙ 19 →∙ M) where
      module P = TodaSuspendedPeriod.At 8 2 2 3 refl (ν 1) α β using (module K; Left; Right; order)
      abstract
        left : P.Left
        left u = PT.rec (ST.squash₂ _ _) (λ { (v , t) →
          cong (ST.map (_∘∙ up∙ 2 β)) (sym t)
          ∙ cong ∣_∣₂ (∘∙-assoc v (up∙ 2 q) (up∙ 2 β) ∙ cong (v ∘∙_) (sym (compose 2 q β)))
          ∙ NuEightAction.Seven.vanishes v ∣ up∙ 2 (q ∘∙ β) ∣₂ })
          (Extension.At.factor d 1 u (isContr→isProp (fifth-stem 0) _ _))

        right : P.Right
        right v = multiply A₇ ∣ ν 2 ∘∙ v ∣₂ 4 2
          ∙ cong (pos 4 ℤ[ A₇ ]·_) (FourteenNuTorsion.twice ∣ v ∣₂) ∙ rUnitℤ· A₇ (pos 4)

        power : (x : fst A₇) → P.K.Member x → Period 8 A₇ x
        power = P.order seven-injective (Chart.period 23 _ (third-stem 2) ∣ ν 2 ∣₂) middle left right

  abstract
    -- This bound works for every Moore lift with a bracket value.
    bound : (z : fst Correction.G) (x : fst A₇) → Represents z x → Period 8 A₇ x
    bound z x = PT.rec (V.is-set _ _) λ { (β , _ , m) → At.power β x m }

    eight : (x : fst A₇) → Represents Lifted.β x → Period 8 A₇ x
    eight = bound Lifted.β

    more-than-two : (x : fst A₇) → Represents Lifted.β x → ¬ Period 2 A₇ x
    more-than-two x m t = KappaStabilization.no-negative x x m m
      (GroupTheory.·CancelL A₇ x (V.·InvR x ∙ sym (cong (x V.·_) (sym (V.·IdR x)) ∙ t)))

    fourth : (x : fst A₇) → Represents Lifted.β x →
      Period 4 A₇ x ⊎ (pos 4 ℤ[ A₇ ]· x ≡ I.νζ)
    fourth x m = PT.rec (isProp⊎ (V.is-set _ _) (V.is-set _ _) (λ p q → I.nonzero (sym q ∙ p)))
      (Sum.map (λ p → sym (homPresℤ· include z (pos 4)) ∙ cong fst p)
        (λ p → sym (homPresℤ· include z (pos 4)) ∙ cong fst p ∙ location)) (Compare.cases z)
      where
      z : fst Binary.Binary
      z = x , eight x m
