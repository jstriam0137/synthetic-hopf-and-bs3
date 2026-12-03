{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.StableMilnorChangeOfBasis where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.Data.Nat.Order using (_<_; ≤-refl)
open import Cubical.Data.List using ([])
open import Cubical.Data.Bool using (true; false)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Instances.Pi using (ΠAbGroup)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupEquiv; compGroupHom; GroupEquiv→GroupHom)
open import HopfInvariantOne.Algebra.AugmentedTensorContraction using (Scalars)
open import HopfInvariantOne.Algebra.AdemRewriting using (BasisWord)
import HopfInvariantOne.Algebra.DirectSumSelection as Direct
import HopfInvariantOne.Algebra.MilnorAdmissibleExponents as Exp
import HopfInvariantOne.Geometry.StableProjectiveMilnorReaders as Read
import HopfInvariantOne.Geometry.StableMilnorDegreeIndependence as Shift
import HopfInvariantOne.Geometry.TaggedExternalRead as Tagged

module At (d : ℕ) where
  module Sum = Direct.Construction (BasisWord d) (λ _ → Scalars) using (Total; basis; hom-agreement)
  Free = Sum.Total
  Index = Exp.InDegree.Exponents d
  Coordinates = ΠAbGroup {X = Index} (λ _ → Scalars)
  module InWindow (k : ℕ) (small : d < suc k) where
    module R = Read.InWindow k d small using (chart; coordinate; H; module B; module M)
    coordinate-map : AbGroupEquiv Free Coordinates
    coordinate-map = compGroupEquiv R.B.equivalence R.chart

  module Compare (k l : ℕ) (s : d < suc k) (t : d < suc l) where
    module Left = InWindow k s
    module Right = InWindow l t
    module Same = Shift.At k l d s t using (module Words)
    left right : AbGroupHom Free Coordinates
    left = GroupEquiv→GroupHom Left.coordinate-map
    right = GroupEquiv→GroupHom Right.coordinate-map
    private
      axis : ∀ j b → left .fst (Sum.basis j .fst b) ≡ right .fst (Sum.basis j .fst b)
      axis j false = IsGroupHom.pres1 (compGroupHom (Sum.basis j) left .snd) ∙ sym (IsGroupHom.pres1 (compGroupHom (Sum.basis j) right .snd))
      axis j true = funExt λ i → cong (Tagged.read _ (W.Left.raw (Shift.At.key₁ k l d s t i))) (Left.R.B.on-word j)
        ∙ W.stable i ∙ sym (cong (Tagged.read _ (W.Right.raw (Shift.At.key₂ k l d s t i))) (Right.R.B.on-word j))
        where module W = Same.Words [] (j .fst)
    agrees : ∀ x → left .fst x ≡ right .fst x
    agrees = Sum.hom-agreement Coordinates left right axis

  canonical : AbGroupEquiv Free Coordinates
  canonical = InWindow.coordinate-map d ≤-refl
  realizes : ∀ k (small : d < suc k) x → InWindow.coordinate-map k small .fst .fst x ≡ canonical .fst .fst x
  realizes k small = Compare.agrees k d small ≤-refl
