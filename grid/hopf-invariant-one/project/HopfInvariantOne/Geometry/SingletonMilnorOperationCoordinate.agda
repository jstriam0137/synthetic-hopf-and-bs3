{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.SingletonMilnorOperationCoordinate where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Foundations.Equiv using (invEq; retEq)
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Data.Bool using (Bool; false; true; true≢false)
open import Cubical.Data.FinSet.Base using (isFinOrd→isFinSet)
open import Cubical.Data.FinSet.Properties using (isFinSet→Discrete)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (invGroupEquiv)
import Cubical.Data.Empty as Empty
open import HopfInvariantOne.Algebra.AdemRewriting using (BasisWord)
open import HopfInvariantOne.Algebra.AugmentedTensorContraction using (Scalars)
import HopfInvariantOne.Algebra.MilnorAdmissibleExponents as Index
import HopfInvariantOne.Algebra.AdmissibleEnumeration as Fin
import HopfInvariantOne.Algebra.FiniteDirectSumCoordinates as Direct
import HopfInvariantOne.Geometry.StableMilnorChangeOfBasis as M
import HopfInvariantOne.Geometry.StableCoefficientBasisTest as W

module At (d : ℕ) (θ : BasisWord d) (unique : (j : BasisWord d) → j ≡ θ) where
  private
    module A = M.At d using (Free; Index; Coordinates; canonical)
    module C = Direct.Canonical (BasisWord d) (isFinSet→Discrete (isFinOrd→isFinSet (Fin.InDegree.enumeration d))) Scalars using (forward; basis-diagonal)
    a = W.word d θ
    v : A.Coordinates .fst
    v = A.canonical .fst .fst a
    all-indices : (r s : A.Index) → r ≡ s
    all-indices r s = sym (Iso.ret iso r) ∙ cong (Iso.inv iso) (unique (Iso.fun iso r) ∙ sym (unique (Iso.fun iso s))) ∙ Iso.ret iso s
      where iso = Index.InDegree.iso d
    nonzero : v ≡ AbGroupStr.0g (A.Coordinates .snd) → Empty.⊥
    nonzero eq = true≢false (sym (C.basis-diagonal θ true) ∙ cong (λ z → C.forward .fst z θ) az ∙ funExt⁻ (IsGroupHom.pres1 (C.forward .snd)) θ)
      where
      az : a ≡ AbGroupStr.0g (A.Free .snd)
      az = sym (retEq (A.canonical .fst) a) ∙ cong (invEq (A.canonical .fst)) eq ∙ IsGroupHom.pres1 (invGroupEquiv A.canonical .snd)
  read : (r : A.Index) → v r ≡ true
  read r = use (v r) refl
    where
    use : (b : Bool) → v r ≡ b → v r ≡ true
    use true p = p
    use false p = Empty.rec (nonzero (funExt λ s → cong v (all-indices s r) ∙ p))
