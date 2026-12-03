{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.StableCartanCoproductCounits where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (invEq; retEq)
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Nat using (ℕ; _+_; +-zero)
open import Cubical.Data.Bool using (true; _and_; and-identityʳ)
open import Cubical.Algebra.AbGroup.TensorProduct using (_⊗_)
import HopfInvariantOne.Algebra.MilnorAdmissibleExponents as E
import HopfInvariantOne.Algebra.MilnorSingleSlotProductIndex as M
import HopfInvariantOne.Algebra.MilnorSingleSlotMonoidLaws as Laws
import HopfInvariantOne.Geometry.SingletonMilnorOperationCoordinate as Single
import HopfInvariantOne.Geometry.StableCoefficientBasisTest as Words
import HopfInvariantOne.Geometry.StableReducedOperationUnit as Unit
import HopfInvariantOne.Geometry.StableMilnorChangeOfBasis as C
import HopfInvariantOne.Geometry.StableOperationGradedProduct as O
import HopfInvariantOne.Geometry.StableOperationCartanCoproduct as D

private
  module One = Single.At 0 Unit.unitWord Words.unit-word using (read)
  ε-index : (u : M.Index 0) → u ≡ Laws.unit-index
  ε-index u = sym (Iso.ret iso u) ∙ cong (Iso.inv iso) (Words.unit-word (Iso.fun iso u)
    ∙ sym (Words.unit-word (Iso.fun iso Laws.unit-index))) ∙ Iso.ret iso Laws.unit-index
    where iso = E.InDegree.iso 0
  V : ℕ → Type₀
  V d = O.Operations d .fst
  natural : {d e : ℕ} (p : d ≡ e) (a : V d) (r : M.Index d) →
    C.At.canonical d .fst .fst a r ≡ C.At.canonical e .fst .fst (subst V p a) (subst M.Index p r)
  natural {d} p a r = J (λ e p → C.At.canonical d .fst .fst a r ≡ C.At.canonical e .fst .fst (subst V p a) (subst M.Index p r))
    (sym (cong₂ (C.At.canonical d .fst .fst) (substRefl {B = V} a) (substRefl {B = M.Index} r))) p
module At (d : ℕ) where
  private
    module L = D.At 0 d using (chart; on-pure; on-monomials; coproduct)
    module R = D.At d 0 using (chart; on-pure; on-monomials; coproduct)
  left : (a : V d) → L.coproduct .fst a ≡ _⊗_ {AGr = O.Operations 0} {BGr = O.Operations d} Unit.unit a
  left a = sym (retEq (L.chart .fst) _) ∙ cong (invEq (L.chart .fst)) (funExt λ { (u , r) →
    L.on-monomials a u r ∙ cong (C.At.canonical d .fst .fst a) (cong (λ v → M.At.product v r) (ε-index u) ∙ Laws.left-unit r)
    ∙ sym (cong (_and C.At.canonical d .fst .fst a r) (One.read u)) ∙ sym (L.on-pure Unit.unit a u r) }) ∙ retEq (L.chart .fst) _
  right : (a : V (d + 0)) → R.coproduct .fst a ≡ _⊗_ {AGr = O.Operations d} {BGr = O.Operations 0} (subst V (+-zero d) a) Unit.unit
  right a = sym (retEq (R.chart .fst) _) ∙ cong (invEq (R.chart .fst)) (funExt λ { (r , u) →
    R.on-monomials a r u ∙ natural (+-zero d) a (M.At.product r u)
    ∙ cong f (cong (subst M.Index (+-zero d)) (cong (M.At.product r) (ε-index u)) ∙ Laws.right-unit r)
    ∙ sym (and-identityʳ (f r)) ∙ sym (cong (f r and_) (One.read u))
    ∙ sym (R.on-pure (subst V (+-zero d) a) Unit.unit r u) }) ∙ retEq (R.chart .fst) _
    where f = C.At.canonical d .fst .fst (subst V (+-zero d) a)
