{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module FifteenMiddle where

-- H₇ selects the retraction onto the two binary kernel classes on S⁷.
-- Applying η and taking the trace on S⁸ next retracts ker E² on S⁹.
-- Both choices respect the common marked chart on S¹¹.

open import Cubical.Foundations.Prelude
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as S
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties

private module FifteenNineRetraction where
  -- Precompose by η, desuspend once, read the octonionic coordinate,
  -- then retract the two marked η-multiples. Precomposition first is
  -- essential: the suspension onto π₂₅(S⁹) is surjective.
  open import Cubical.Foundations.Equiv using (invEq; secEq; retEq)
  open import Cubical.Foundations.Pointed using (∘∙-assoc)
  open import Cubical.Homotopy.Group.SuspensionMap using (suspMap)
  open import StableStems.Range using (module Stem)
  open import BS3OctonionicProjection using (projection)
  open import SuspensionComposition using (module Post)
  open import HopfLiftDesuspension using (suspend-composite-at)
  open import LowProducts using (η)
  open import MuProduct using (module Right)
  open import FifteenSevenLower using (A; two)
  open import FifteenNineDescent using (B₉)
  open import FifteenOctonionCoordinates using (put; put₉)
  open import EightLetterBoundary renaming (A to B₈; E to E₈) using ()
  import SixteenEighthPassage as Next
  import ChosenEtaRetraction as R
  import NineProducts
  import OctonionicTrace
  open S using (∣_∣₂)

  private
    module O = OctonionicTrace.At 22
    e = Stem.stabilize 8 5
    k = Stem.stabilize 9 4
    b = compGroupHom (GroupEquiv→GroupHom (invGroupEquiv k))
      (compGroupHom R.retract (GroupEquiv→GroupHom e))
    module Read = O.Test.Along.Onto b (λ x → two (fst b x))
      (λ x → T.∣ invEq (fst (Stem.step 9 3)) x , secEq (fst (Stem.step 9 3)) x ∣₁)
      Next.kernel Next.onto
    inner = Right.by-η (S₊∙ 15) 20
    middle = Right.by-η (S₊∙ 8) 20
    outer = Right.by-η (S₊∙ 9) 21

    abstract
      suspend : (x : fst B₈) → fst Next.E₈ (fst middle x) ≡ fst outer (fst E₈ x)
      suspend = S.elim (λ _ → S.isSetPathImplicit) λ g →
        cong ∣_∣₂ (suspend-composite-at 22 23 g (η 20))

      compose : (x : fst A) → fst middle (fst put x) ≡ fst O.put (fst inner x)
      compose = S.elim (λ _ → S.isSetPathImplicit) λ g →
        cong ∣_∣₂ (∘∙-assoc projection g (η 20))

      stable : (x : fst (Stem.G 8 0)) →
        fst (fst k) (fst NineProducts.by-η x) ≡ fst inner (fst (fst e) x)
      stable = S.elim (λ _ → S.isSetPathImplicit) λ g →
        Post.natural 19 18 10 (suspMap 17 g) 4 ∣ η 16 ∣₂

      retract : (x : fst (Stem.G 8 0)) → fst b (fst inner (fst (fst e) x)) ≡ fst (fst e) x
      retract x = cong (fst b) (sym (stable x)) ∙ cong (fst (fst e))
        (cong (fst R.retract) (retEq (fst k) (fst NineProducts.by-η x)) ∙ R.section x)

  read : GroupHom B₉ A
  read = compGroupHom outer Read.hom

  abstract
    section : (x : fst A) → fst read (fst put₉ x) ≡ x
    section x = cong (fst Read.hom)
        (sym (suspend (fst put x)) ∙ cong (fst Next.E₈) (compose x))
      ∙ Read.section (fst inner x)
      ∙ cong (fst (compGroupHom inner b)) (sym (secEq (fst e) x))
      ∙ retract (invEq (fst e) x) ∙ secEq (fst e) x

open import Cubical.Data.Sigma using (≡-×)
open import Cubical.Homotopy.Group.Base using (π'Gr; π'-comm)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import ChosenCharts using (C; _⊕_)
open import Cubical.Data.Fin.Base using (fzero; fone)
open import SplitKernel using (Klein; C₂)
open import GroupEquivalenceDescent using (equiv-set)
open import EighthClassification using (eighth-stem)
open import FifteenThroughSeven using (G₇; G₈; G₉; G₁₀; module Charts; module Kernel; injective)
open import FifteenThroughEleven using (module Lower; Odd; module Via; Small)
open import FifteenSevenLower using (A; e; B₇)
open import FifteenSevenRetraction using (selected)
open import FifteenSigmaColumn using (up; killed)
open import FifteenOctonionCoordinates using (E₇; D; head; tail; put; put₉)
open import FifteenMiddleDifferential using (rise)
open import FifteenOddMarked using (odd)
open import EightLetterBoundary renaming (A to B₈) using ()
open import EightLetterRestriction using (encode; one; u; letter)
open import EightLetterComparison using (compare)
import FifteenMiddleDifferential as Diff
import FifteenTwelfthPassage as Passage
import FifteenStructure as Stable
import NineSeparation
import SelectedJamesPairs
open import FifteenNineDescent using (B₉; B₁₀; E₉; E₁₀; q; onto)
open import FifteenMiddleKernel using (line₁₀; zero; high)
import RetractedKernel
import SplitAxis
open IsGroupHom

module Split = RetractedKernel.Split put₉ FifteenNineRetraction.read q FifteenNineRetraction.section
    (killed injective) Kernel.exact (onto NineSeparation.live)

private
  module K = Diff.At NineSeparation.live injective
  module Cup = SelectedJamesPairs.At.Cup 6
  module J = SelectedJamesPairs.At.With 6 encode one u letter
  module P = Charts.P
  axis = eighth-stem 5
  space = A ⊕ P.Reduced
  read : GroupEquiv G₇ space
  read = GroupEquivDirProd axis (GroupEquivDirProd idGroupEquiv odd)

Low = (C 8 ⊕ C 2) ⊕ Odd
short : fst Low
short = (fzero , fone) , GroupStr.1g (snd Odd)

module At (stable : GroupEquiv Stable.Model Stable.A)
    (marked : fst (fst stable) Stable.mark ≡ Stable.ηκ) where
  module M = Lower.Marked stable marked
  private
    abstract
      lifted : fst up (fst (fst M.eleven) P.mark) ≡ Stable.ηκ
      lifted = cong (fst (compGroupHom Passage.E₁₂ Passage.up)) (M.suspends P.mark)
        ∙ cong (fst Passage.up) M.short-twelve ∙ M.short-thirteen

    module Over (h : Cup.James) (p : Cup.Agreement encode u h) where
      module H = K.With h (compare h p)
      module Bridge = Charts.Marked
        D (fst selected) rise H.d M.eleven (snd selected)
        K.off K.low H.bit H.nz H.annihilate H.high
        (H.short _ lifted)

    module Pick = J.Value equiv-set (λ h p → Over.Bridge.chart h p)

  twenty-two-seven : GroupEquiv G₇ B₇
  twenty-two-seven = compGroupEquiv read Pick.value

  twenty-three-eight : GroupEquiv G₈ B₈
  twenty-three-eight = compGroupEquiv (GroupEquivDirProd axis twenty-two-seven) e

  abstract
    boundary : (x : fst Klein) → fst (fst twenty-two-seven) (x , GroupStr.1g (snd Low))
      ≡ fst D (fst (fst axis) x)
    boundary x = T.rec (S.squash₂ _ _) (λ { (h , p , t) →
      cong (λ z → fst (fst z) (fst (fst read) (x , GroupStr.1g (snd Low)))) t
      ∙ cong (λ z → fst (fst (Over.Bridge.chart h p)) (fst (fst axis) x , z))
          (≡-× refl (pres1 (snd odd)))
      ∙ Over.Bridge.axis h p (fst (fst axis) x) }) Pick.possible

    octonion : (x : fst Klein) → fst (fst twenty-three-eight) (x , GroupStr.1g (snd G₇))
      ≡ fst put (fst (fst axis) x)
    octonion x = cong (λ z → fst (fst e) (fst (fst axis) x , z)) (pres1 (snd twenty-two-seven))
      ∙ head (fst (fst axis) x)

    suspension : (x : fst G₇) → fst (fst twenty-three-eight) (GroupStr.1g (snd Klein) , x)
      ≡ fst E₇ (fst (fst twenty-two-seven) x)
    suspension x = cong (λ z → fst (fst e) (z , fst (fst twenty-two-seven) x)) (pres1 (snd axis))
      ∙ tail (fst (fst twenty-two-seven) x)

    short-seven : (x : fst Klein) → fst up (fst rise
      (fst (fst twenty-two-seven) (x , short))) ≡ Stable.ηκ
    short-seven x = T.rec (S.squash₂ _ _) (λ { (h , p , t) → cong (fst up)
      (cong (λ z → fst rise (fst (fst z) (fst (fst read) (x , short)))) t
        ∙ cong (λ z → fst rise (fst (fst (Over.Bridge.chart h p)) (fst (fst axis) x , z)))
          (≡-× refl (pres1 (snd odd)))
        ∙ Over.Bridge.marked h p (fst (fst axis) x)) ∙ lifted }) Pick.possible

  module Upper = Via.At odd stable marked
  private
    b = Upper.eleven
    module Ten = SplitAxis.At (π'-comm 23 {A = S₊∙ 10}) line₁₀ E₁₀
      (compGroupHom Split.section E₉) Kernel.K.second zero high Split.lifts idGroupEquiv b

  twenty-four-nine : GroupEquiv G₉ B₉
  twenty-four-nine = compGroupEquiv (GroupEquivDirProd axis b) Split.chart

  twenty-five-ten : GroupEquiv G₁₀ B₁₀
  twenty-five-ten = Ten.chart

  abstract
    sigma : (x : fst Klein) → fst (fst twenty-four-nine) (x , GroupStr.1g (snd Small))
      ≡ fst put₉ (fst (fst axis) x)
    sigma x = cong (λ z → fst (fst Split.chart) (fst (fst axis) x , z)) (pres1 (snd b))
      ∙ Split.axis (fst (fst axis) x)

    whitehead : fst (fst twenty-five-ten) (fone , GroupStr.1g (snd Small)) ≡ fst line₁₀ fone
    whitehead = Ten.kernel fone

    projects-nine : (x : fst Klein) (y : fst Small) →
      fst q (fst (fst twenty-four-nine) (x , y)) ≡ fst (fst b) y
    projects-nine x y = Split.projects (fst (fst axis) x , fst (fst b) y)

    projects-ten : (x : fst C₂) (y : fst Small) →
      fst E₁₀ (fst (fst twenty-five-ten) (x , y)) ≡ fst (fst b) y
    projects-ten = Ten.projects

-- The mere forms suffice for applications to higher diagonals.
abstract
  twenty-two-seven : T.∥ GroupEquiv G₇ (π'Gr 21 (S₊∙ 7)) ∥₁
  twenty-two-seven = T.map (λ { (e , p) → At.twenty-two-seven e p }) (Stable.Sphere.chart 0)

  twenty-three-eight : T.∥ GroupEquiv G₈ (π'Gr 22 (S₊∙ 8)) ∥₁
  twenty-three-eight = T.map (λ { (e , p) → At.twenty-three-eight e p }) (Stable.Sphere.chart 0)

  twenty-four-nine : T.∥ GroupEquiv G₉ (π'Gr 23 (S₊∙ 9)) ∥₁
  twenty-four-nine = T.map (λ { (e , p) → At.twenty-four-nine e p }) (Stable.Sphere.chart 0)

  twenty-six-eleven : T.∥ GroupEquiv Small (π'Gr 25 (S₊∙ 11)) ∥₁
  twenty-six-eleven = T.map (λ { (e , p) → At.Upper.eleven e p }) (Stable.Sphere.chart 0)
