{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ProbeR43Projective where

-- Apply the same comparison on the suspended monomial and on
-- the fourfold desuspension used to read the integral variable.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Cohomology.EilenbergMacLane.Base using (0ₕ∙)
open import Cubical.HITs.SetTruncation using (∣_∣₂; squash₂)
import Cubical.HITs.PropositionalTruncation as T
open import AdamsTerms using (H)
open IsGroupHom
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isConnectedEM)
open import SuspendedProjectiveClass using (K)
import Cubical.HITs.SetTruncation as ST
open import TowerProbeBase using (B)
import SuspendedProjectiveIntegral as Section
import SuspendedEvenSection as Even
import EvenProjectiveSection

open import Cubical.Homotopy.EilenbergMacLane.Base using (hLevelEM)
open import TowerProbe using (P)
open import TowerProbeTests using (module FirstTest)
open import ProbeComparisonEntries using (jp; ic)
open import ProbeR43Square using (Bridge; y; z; square)
import TowerProbeLines as Lines
import ProbeFirstMonomial as Mon
import ProbeR43Joined as Joined
import R43JoinedSquare as JS
import ProjectiveOverlap
import R43ProjectiveEvaluation as Eval

U = FirstTest.X
u = fst Mon.pair
ju = ic ∘∙ u

module AtP where
  open Lines public using (gap46; gap50; gap52; gap54; gap58)
  ψ = Lines.χp
  module A = Eval.On P (Section.In.section 3 43) (Section.In.section 7 43)
    (Even.Over.section B 8 43 (λ y → EvenProjectiveSection.pair 4 (ST.map fst y)))
    (Even.Over.section B 14 43 (λ y → EvenProjectiveSection.pair 7 (ST.map fst y)))
    gap50 gap52 gap58 ψ
  module For (h : Bridge) where
    private module L = A.Apply (λ t → y (fst jp t)) (λ t → z (fst jp t)) (λ t → square h (fst jp t))
    abstract
      mark : A.M.Null (λ t → Joined.On.defect h (fst jp t))
      mark = A.N.add-null (A.N.constant JS.offset) L.mark

module AtU where
  gap46 : (x : fst (H U 46)) → x ≡ 0ₕ∙ 46
  gap46 = ST.elim (λ _ → ST.isSetPathImplicit) λ f → T.rec (ST.squash₂ _ _) (cong ∣_∣₂)
    (ProjectiveOverlap.clear 39 3 (K 46) (isConnectedEM 46) (hLevelEM ℤ/2 46) f)
  gap50 : (x : fst (H U 50)) → x ≡ 0ₕ∙ 50
  gap50 = ST.elim (λ _ → ST.isSetPathImplicit) λ f → T.rec (ST.squash₂ _ _) (cong ∣_∣₂)
    (ProjectiveOverlap.clear 39 5 (K 50) (isConnectedEM 50) (hLevelEM ℤ/2 50) f)
  gap52 : (x : fst (H U 52)) → x ≡ 0ₕ∙ 52
  gap52 = ST.elim (λ _ → ST.isSetPathImplicit) λ f → T.rec (ST.squash₂ _ _) (cong ∣_∣₂)
    (ProjectiveOverlap.clear 39 6 (K 52) (isConnectedEM 52) (hLevelEM ℤ/2 52) f)
  gap54 : (x : fst (H U 54)) → x ≡ 0ₕ∙ 54
  gap54 = ST.elim (λ _ → ST.isSetPathImplicit) λ f → T.rec (ST.squash₂ _ _) (cong ∣_∣₂)
    (ProjectiveOverlap.clear 39 7 (K 54) (isConnectedEM 54) (hLevelEM ℤ/2 54) f)
  gap58 : (x : fst (H U 58)) → x ≡ 0ₕ∙ 58
  gap58 = ST.elim (λ _ → ST.isSetPathImplicit) λ f → T.rec (ST.squash₂ _ _) (cong ∣_∣₂)
    (ProjectiveOverlap.clear 39 9 (K 58) (isConnectedEM 58) (hLevelEM ℤ/2 58) f)

  ψ = FirstTest.test
  module A = Eval.On U (Section.In.section 5 39) (Section.In.section 9 39)
    (Even.Over.section B 12 39 (λ y → EvenProjectiveSection.pair 6 (ST.map fst y)))
    (Even.Over.section B 18 39 (λ y → EvenProjectiveSection.pair 9 (ST.map fst y)))
    gap50 gap52 gap58 ψ
  module For (h : Bridge) where
    private module L = A.Apply (λ t → y (fst ju t)) (λ t → z (fst ju t)) (λ t → square h (fst ju t))
    abstract
      mark : A.M.Null (λ t → Joined.On.defect h (fst ju t))
      mark = A.N.add-null (A.N.constant JS.offset) L.mark
