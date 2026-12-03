{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.EMAdmissiblePolynomialHom where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Data.Nat using (ℕ; isSetℕ)
open import Cubical.Data.Nat.Order using (≤-refl)
open import Cubical.Data.FinSet.Base using (isFinOrd→isFinSet)
open import Cubical.Data.Sigma using (Σ≡Prop)
open import Cubical.Data.Bool using (true; false)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom; invGroupEquiv; GroupEquiv→GroupHom)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomGr)
import HopfInvariantOne.Algebra.FiniteBinaryBasisRecognition as Recognition
import HopfInvariantOne.Serre.AdmissibleHomogeneousPresentation as Full
import HopfInvariantOne.Serre.AdmissibleFiberMaskCount as Count
import HopfInvariantOne.Geometry.EMAdmissibleMaskIndependence as Mask
import HopfInvariantOne.Geometry.EMAdmissiblePowerChart as Chart

module At (k d : ℕ) where
  module F = Full.At k d using (module D; module P; Slice; named; presentation; at-mask)
  module C = Chart.At k d using (module B; value; Previous)
  module G = Mask.At.In.G k d d ≤-refl using (synthesis; on-generator)
  H = coHomGr d ℤ/2 C.B.X
  Source = F.P.Homogeneous d
  abstract
    epsilon : AbGroupHom Source H
    epsilon = compGroupHom (GroupEquiv→GroupHom (invGroupEquiv F.presentation)) G.synthesis
    computes : (x : F.D.Total .fst) → epsilon .fst (F.presentation .fst .fst x) ≡ G.synthesis .fst x
    computes x = cong (G.synthesis .fst) (retEq (F.presentation .fst) x)
    on-mask : (i : F.Slice) → epsilon .fst (F.P.monomial d (F.named .fst i .fst) (F.named .fst i .snd)) ≡ C.value d i
    on-mask i = cong (epsilon .fst) (sym (F.at-mask i)) ∙ computes (F.D.basis i .fst true) ∙ G.on-generator i
  module From (previous : C.Previous) where
    private
      module P = C.Previous previous using (chart; selected; missing)
      module R = Recognition.At F.Slice (isFinOrd→isFinSet (Count.At.labels k d d ≤-refl)) H using (module From)
      detects : isEquiv (G.synthesis .fst)
      detects = R.From.verifies G.synthesis (P.chart d ≤-refl)
        (λ i → cong (λ z → P.chart d ≤-refl .fst .fst z i) (G.on-generator i) ∙ P.selected d ≤-refl i)
        (λ i j ne → cong (λ z → P.chart d ≤-refl .fst .fst z j) (G.on-generator i) ∙ P.missing d ≤-refl i j (λ e → ne (Σ≡Prop (λ _ → isSetℕ _ _) e)))
    abstract
      verifies : isEquiv (epsilon .fst)
      verifies = subst isEquiv (funExt λ p → sym (computes (invEq (F.presentation .fst) p))
        ∙ cong (epsilon .fst) (secEq (F.presentation .fst) p)) (compEquiv (invEquiv (F.presentation .fst)) (G.synthesis .fst , detects) .snd)
