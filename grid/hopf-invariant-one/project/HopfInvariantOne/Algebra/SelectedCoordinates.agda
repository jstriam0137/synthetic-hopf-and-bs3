{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Algebra.SelectedCoordinates where

-- An actual direct-sum block is detected by the retained coordinates;
-- coefficient functionals on any equivalent group agree with these
-- coordinates as soon as they agree on the literal selected basis.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Data.Bool.Base using (Bool; true; false)
open import Cubical.Data.FinSet using (isFinSet)
open import Cubical.Relation.Nullary using (Discrete)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Algebra.Group.Subgroup using (kerGroup≡)
import HopfInvariantOne.Algebra.AugmentedTensorContraction as AC
import HopfInvariantOne.Algebra.DirectSumSubsetBasis as Subset
import HopfInvariantOne.Algebra.FiniteMatrixSelection as Matrix

module Construction (I : Type₀) (di : Discrete I) (fi : isFinSet I) (keep : I → Bool) where
  private
    module S = Subset.Construction I AC.Scalars keep
    module D = Matrix.At I di
  read : I → AbGroupHom S.Selected.Group AC.Scalars
  read i = compGroupHom S.Selected.inclusion (D.read i)

  excluded-zero : (i : I) → keep i ≡ false → (x : S.Selected.Group .fst) → read i .fst x ≡ false
  excluded-zero i k x = cong (D.read i .fst) (sym (S.Selected.fixed x))
    ∙ D.select-coordinate keep i (x .fst) ∙ cong (λ b → Cubical.Data.Bool.Base._and_ b (read i .fst x)) k

  ext : (x y : S.Selected.Group .fst) → ((i : S.Index) → read (i .fst) .fst x ≡ read (i .fst) .fst y) → x ≡ y
  ext x y p = kerGroup≡ S.Selected.discard (D.coordinates-ext fi (x .fst) (y .fst) λ i → cases i (keep i) refl)
    where
    cases : (i : I) (b : Bool) → keep i ≡ b → read i .fst x ≡ read i .fst y
    cases i false k = excluded-zero i k x ∙ sym (excluded-zero i k y)
    cases i true k = p (i , k)

  basis-agreement : {H : AbGroup ℓ-zero} (f g : AbGroupHom S.Selected.Group H)
    → ((i : S.Index) → f .fst (S.toSubset .fst (S.Basis.basis i .fst true)) ≡ g .fst (S.toSubset .fst (S.Basis.basis i .fst true)))
    → (x : S.Selected.Group .fst) → f .fst x ≡ g .fst x
  basis-agreement f g on-true x = cong (f .fst) (sym (S.to-from x))
    ∙ S.Basis.hom-agreement _ u v on-basis (S.fromSubset .fst x) ∙ cong (g .fst) (S.to-from x)
    where
    u = compGroupHom S.toSubset f
    v = compGroupHom S.toSubset g
    on-basis : (i : S.Index) (a : Bool) → u .fst (S.Basis.basis i .fst a) ≡ v .fst (S.Basis.basis i .fst a)
    on-basis i true = on-true i
    on-basis i false = cong (u .fst) (IsGroupHom.pres1 (S.Basis.basis i .snd)) ∙ IsGroupHom.pres1 (u .snd)
      ∙ sym (IsGroupHom.pres1 (v .snd)) ∙ cong (v .fst) (sym (IsGroupHom.pres1 (S.Basis.basis i .snd)))

  module Comparison (H : AbGroup ℓ-zero) (E : AbGroupEquiv S.Selected.Group H) (coeff : S.Index → AbGroupHom H AC.Scalars)
    (on-basis : (i j : S.Index) → coeff i .fst (E .fst .fst (S.toSubset .fst (S.Basis.basis j .fst true)))
      ≡ D.read (i .fst) .fst (S.All.basis (j .fst) .fst true)) where

    reads : (i : S.Index) (x : S.Selected.Group .fst)
      → coeff i .fst (E .fst .fst x) ≡ read (i .fst) .fst x
    reads i = basis-agreement (compGroupHom (GroupEquiv→GroupHom E) (coeff i)) (read (i .fst)) (on-basis i)

    separates : (x y : H .fst) → ((i : S.Index) → coeff i .fst x ≡ coeff i .fst y) → x ≡ y
    separates x y p = sym (secEq (E .fst) x) ∙ cong (E .fst .fst) (ext (invEq (E .fst) x) (invEq (E .fst) y)
      (λ i → sym (reads i (invEq (E .fst) x)) ∙ cong (coeff i .fst) (secEq (E .fst) x) ∙ p i
        ∙ cong (coeff i .fst) (sym (secEq (E .fst) y)) ∙ reads i (invEq (E .fst) y)))
      ∙ secEq (E .fst) y
