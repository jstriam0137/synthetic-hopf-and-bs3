{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Algebra.FiniteDualTensorCoordinates where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Data.Bool using (Bool; false; true; _and_; and-identityʳ)
open import Cubical.Data.FinSet.Base using (isFinSet)
open import Cubical.Data.FinSet.Properties using (isFinSet→Discrete)
open import Cubical.Data.FinSet.Constructors using (isFinSet×)
open import Cubical.Relation.Nullary using (Dec; yes; no)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Instances.Pi using (ΠAbGroup)
open import Cubical.Algebra.AbGroup.TensorProduct
open import Cubical.Algebra.CommRing using (CommRingStr)
open import Cubical.Algebra.CommRing.Instances.Bool using (BoolCR)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupEquiv; invGroupEquiv; makeIsGroupHom; GroupEquiv→GroupHom)
open import HopfInvariantOne.Algebra.AugmentedTensorContraction using (Scalars)
import HopfInvariantOne.Algebra.FiniteDirectSumCoordinates as Coords
import HopfInvariantOne.Algebra.TensorF2Bases as Basis
import HopfInvariantOne.Algebra.TensorF2BasisComputation as Compute
import HopfInvariantOne.Algebra.TensorBasisAgreement as Agree
import HopfInvariantOne.Algebra.FiniteCoordinateDuality as Dual

module At (I J : Type₀) (i-fin : isFinSet I) (j-fin : isFinSet J) where
  ij-fin = isFinSet× (I , i-fin) (J , j-fin)
  module L = Coords.Canonical I (isFinSet→Discrete i-fin) Scalars
  module R = Coords.Canonical J (isFinSet→Discrete j-fin) Scalars
  module T = Coords.Canonical (I × J) (isFinSet→Discrete ij-fin) Scalars
  private module F = CommRingStr (BoolCR .snd)
  private
    kronecker : ∀ i j u v → T.forward .fst (T.S.basis (i , j) .fst true) (u , v)
      ≡ L.forward .fst (L.S.basis i .fst true) u and R.forward .fst (R.S.basis j .fst true) v
    kronecker i j u v = decide (isFinSet→Discrete i-fin i u) (isFinSet→Discrete j-fin j v)
      where
      decide : Dec (i ≡ u) → Dec (j ≡ v) → T.forward .fst (T.S.basis (i , j) .fst true) (u , v)
        ≡ L.forward .fst (L.S.basis i .fst true) u and R.forward .fst (R.S.basis j .fst true) v
      decide (yes a) (yes b) = T.coordinate-same (i , j) (u , v) (λ k → a k , b k) true
        ∙ sym (cong₂ _and_ (L.coordinate-same i u a true) (R.coordinate-same j v b true))
      decide (no a) _ = T.basis-off-diagonal (i , j) (u , v) (λ z → a (cong fst z)) true
        ∙ sym (cong (_and R.forward .fst (R.S.basis j .fst true) v) (L.basis-off-diagonal i u a true))
      decide (yes a) (no b) = T.basis-off-diagonal (i , j) (u , v) (λ z → b (cong snd z)) true
        ∙ sym (cong₂ _and_ (L.coordinate-same i u a true) (R.basis-off-diagonal j v b true))

  module From (A B : AbGroup ℓ-zero) (l : AbGroupEquiv A L.Coordinates) (r : AbGroupEquiv B R.Coordinates) where
    private
      li = compGroupEquiv (L.equivalence i-fin) (invGroupEquiv l)
      ri = compGroupEquiv (R.equivalence j-fin) (invGroupEquiv r)
      module C = Compute.Construction I J A B (invGroupEquiv li) (invGroupEquiv ri)
      module Check = Agree.At.Bases I J A B li ri
      target = Basis.Construction.equivalence I J A B (invGroupEquiv li) (invGroupEquiv ri)
    chart : AbGroupEquiv (A ⨂ B) T.Coordinates
    chart = compGroupEquiv target (T.equivalence ij-fin)
    private
      pure : AbGroupHom (A ⨂ B) T.Coordinates
      pure = ⨂→AbGroup-elim-hom T.Coordinates (λ ab ij → l .fst .fst (ab .fst) (ij .fst) and r .fst .fst (ab .snd) (ij .snd))
        (λ a b c → funExt λ { (u , v) → cong (l .fst .fst a u and_) (funExt⁻ (IsGroupHom.pres· (r .snd) b c) v)
          ∙ F.·DistR+ _ _ _ })
        (λ a b c → funExt λ { (u , v) → cong (_and r .fst .fst c v) (funExt⁻ (IsGroupHom.pres· (l .snd) a b) u)
          ∙ F.·DistL+ _ _ _ })
        (funExt λ { (u , v) → cong₂ _and_ (funExt⁻ (IsGroupHom.pres1 (l .snd)) u) (funExt⁻ (IsGroupHom.pres1 (r .snd)) v) })
      axes : ∀ i j → chart .fst .fst (Check.pair i j) ≡ pure .fst (Check.pair i j)
      axes i j = cong (T.forward .fst) (C.on-pure _ _ i j (retEq (li .fst) _) (retEq (ri .fst) _))
        ∙ funExt λ { (u , v) → kronecker i j u v ∙ sym (cong₂ _and_
          (funExt⁻ (secEq (l .fst) (L.forward .fst (L.S.basis i .fst true))) u)
          (funExt⁻ (secEq (r .fst) (R.forward .fst (R.S.basis j .fst true))) v)) }

    abstract
      on-pure : ∀ a b i j → chart .fst .fst (a ⊗ b) (i , j) ≡ l .fst .fst a i and r .fst .fst b j
      on-pure a b i j = funExt⁻ (Check.agree T.Coordinates (GroupEquiv→GroupHom chart) pure axes (a ⊗ b)) (i , j)
    module DualBasis = Dual.At.From (I × J) ij-fin (A ⨂ B) chart
