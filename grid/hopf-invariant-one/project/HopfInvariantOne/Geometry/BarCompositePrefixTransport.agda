{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.BarCompositePrefixTransport where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; suc; _+_; +-assoc; +-comm; isSetℕ)
open import Cubical.Data.Sigma using (Σ≡Prop)
import Cubical.Data.FinData.Base as F
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.TensorProduct
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
open import HopfInvariantOne.Algebra.AdemRewriting using (BasisWord)
import HopfInvariantOne.Algebra.GradedAbelianTransport as Graded
import HopfInvariantOne.Geometry.BarFusedCoefficientPrefix as Product
import HopfInvariantOne.Geometry.FreeBarFusedPrefix as Nested
import HopfInvariantOne.Geometry.BarCoefficientPrefixLinearity as Linear
import HopfInvariantOne.Geometry.ActualBarProfileTransport as Reindex
import HopfInvariantOne.Geometry.FreeBarMergedSlotValue as Value
import HopfInvariantOne.Geometry.StableOperationGradedProduct as Op
import HopfInvariantOne.Geometry.ActualBarWordSeparation as Basis
import HopfInvariantOne.Geometry.StableMilnorBarCoordinates as Bar
import HopfInvariantOne.Geometry.GradedStableMilnorBarCochains as G
import HopfInvariantOne.Geometry.BoundedSyntheticSteenrodCompleteness as Stable

module At (range : G.Cutoffs) (a b : ℕ) (α : BasisWord (suc a)) (β : BasisWord (suc b)) (t s : ℕ) where
  private
    e f k u v : ℕ
    e = suc a
    f = suc b
    k = a + f
    u = e + (f + t)
    v = suc k + t
    module S = G.In.At range s t using (lists; Bar; module P; module Sum)
    module T (d : ℕ) = G.In.At range (suc s) d using (Bar; lists; module P; module Sum)
    module N = Nested.At range a b α β t using (fused)
    module M = Product.At range a b α β t s using (module Cell)
    module L = Linear.At range k t s using (coefficients; profile)
    slot : Bar.Slot
    slot = G.In.slot range k
    module K = Stable.InWindow (Bar.Slot.k slot) (suc k) (Bar.Slot.window slot) using (equivalence)
  product : Op.Operations (suc k) .fst
  product = Value.At.coefficient slot f e (+-comm f e) α β
  align : u ≡ v
  align = +-assoc e f t
  move : AbGroupHom (T.Bar u) (T.Bar v)
  move = Graded.At.hom T.Bar align

  module Axis (q : S.P.Profile) (l : Basis.Labels (S.lists q)) where
    private
      module C = M.Cell.C q using (p)
      x : Bar.Bar (S.lists q) .fst
      x = Basis.axis (S.lists q) l
      head : Bar.Slot.R.H slot .fst
      head = K.equivalence .fst .fst product
      data-path : Path (T.P.Profile v) (C.p .fst , C.p .snd ∙ align) (L.profile q)
      data-path = Σ≡Prop (λ _ → isSetℕ _ _) (funExt λ { F.zero → refl ; (F.suc j) → refl })
    agrees : move .fst (N.fused s .fst (S.Sum.basis q .fst x)) ≡ L.coefficients .fst product .fst (S.Sum.basis q .fst x)
    agrees = cong (move .fst) (M.Cell.on-axis q l) ∙ Reindex.At.move range (suc s) align C.p (head ⊗ x)
      ∙ λ i → T.Sum.basis v (data-path i) .fst (head ⊗ x)
  abstract
    agrees : compGroupHom (N.fused s) move ≡ L.coefficients .fst product
    agrees = Basis.Total.Into.separates range s t (T.Bar v) (compGroupHom (N.fused s) move) (L.coefficients .fst product) Axis.agrees
