{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Algebra.FiniteBooleanWordBasis where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Data.Nat.Order using (_≤_)
open import Cubical.Data.Fin.Base using (Fin)
open import Cubical.Data.FinSet.Base using (isFinSet)
open import Cubical.Algebra.AbGroup.Instances.Pi using (ΠAbGroup)
open import Cubical.Data.FinSet.Properties using (isFinSet→Discrete)
open import Cubical.Data.Bool using (true; false)
open import Cubical.Relation.Nullary using (Dec; yes; no; ¬_)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom; compGroupEquiv; invGroupEquiv; GroupEquiv→GroupHom)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRedGr)
import Cubical.Algebra.DirectSum.DirectSumHIT.UniversalProperty as UP
import HopfInvariantOne.Algebra.BooleanCharacterLiftStep as Bit
import HopfInvariantOne.Algebra.FiniteDirectSumCoordinates as C
open import HopfInvariantOne.Algebra.AugmentedTensorContraction using (Scalars)

module At (H : AbGroup ℓ-zero) (Labels : Type₀) (finite : isFinSet Labels)
  (read : AbGroupEquiv H (ΠAbGroup {X = Labels} λ _ → Scalars)) (actual : Labels → H .fst)
  (selected : (i : Labels) → read .fst .fst (actual i) i ≡ true)
  (elsewhere : (i j : Labels) → ¬ (i ≡ j) → read .fst .fst (actual i) j ≡ false) where
  private
    dec = isFinSet→Discrete finite
  module S = C.Canonical Labels dec Scalars
  chart : AbGroupEquiv H S.S.Total
  chart = compGroupEquiv read (invGroupEquiv (S.equivalence finite))
  private
    same : (i j : Labels) → read .fst .fst (actual i) j ≡ S.forward .fst (S.S.basis i .fst true) j
    same i j = choose (dec i j)
      where
      choose : Dec (i ≡ j) → read .fst .fst (actual i) j ≡ S.forward .fst (S.S.basis i .fst true) j
      choose (no ne) = elsewhere i j ne ∙ sym (S.basis-off-diagonal i j ne true)
      choose (yes p) = cong (read .fst .fst (actual i)) (sym p) ∙ selected i ∙ sym (S.coordinate-same i j p true)
  computes : (i : Labels) → chart .fst .fst (actual i) ≡ S.S.basis i .fst true
  computes i = cong (invEq (S.equivalence finite .fst)) (funExt (same i)) ∙ retEq (S.equivalence finite .fst) _
  module To (Y : AbGroup ℓ-zero) where
    module Named (two : Bit.Line.Two Y) (images : Labels → Y .fst) where
      private
        linear = UP.⊕HIT→H-hom Labels S.S.Carrier S.S.structure Y (λ i → Bit.Line.hom Y two (images i))
      extend : AbGroupHom H Y
      extend = compGroupHom (GroupEquiv→GroupHom chart) linear
      evaluates : (i : Labels) → extend .fst (actual i) ≡ images i
      evaluates i = cong (linear .fst) (computes i)
    agree : (f g : AbGroupHom H Y) → ((i : Labels) → f .fst (actual i) ≡ g .fst (actual i)) → (x : H .fst) → f .fst x ≡ g .fst x
    agree f g on x = sym (cong (f .fst) (retEq (chart .fst) x)) ∙ S.S.hom-agreement Y left right axis (chart .fst .fst x)
      ∙ cong (g .fst) (retEq (chart .fst) x)
      where
      back = GroupEquiv→GroupHom (invGroupEquiv chart)
      left = compGroupHom back f
      right = compGroupHom back g
      recover : (i : Labels) → back .fst (S.S.basis i .fst true) ≡ actual i
      recover i = cong (back .fst) (sym (computes i)) ∙ retEq (chart .fst) (actual i)
      axis : (i : Labels) (v : _) → left .fst (S.S.basis i .fst v) ≡ right .fst (S.S.basis i .fst v)
      axis i false = IsGroupHom.pres1 (compGroupHom (S.S.basis i) left .snd) ∙ sym (IsGroupHom.pres1 (compGroupHom (S.S.basis i) right .snd))
      axis i true = cong (f .fst) (recover i) ∙ on i ∙ sym (cong (g .fst) (recover i))
