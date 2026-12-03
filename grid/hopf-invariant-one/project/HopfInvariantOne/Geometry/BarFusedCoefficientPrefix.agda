{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.BarFusedCoefficientPrefix where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.TensorProduct
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom; makeIsGroupHom)
import Cubical.Algebra.DirectSum.DirectSumHIT.UniversalProperty as UP
open import HopfInvariantOne.Algebra.AdemRewriting using (BasisWord)
import HopfInvariantOne.Geometry.FreeBarInitialFaceProduct as Product
import HopfInvariantOne.Geometry.FreeBarFusedPrefix as Nested
import HopfInvariantOne.Geometry.FreeBarPositiveOperationChain as Action
import HopfInvariantOne.Geometry.ActualOperationFreeBar as FreeBar
import HopfInvariantOne.Geometry.FreeBarInteriorFacePrefix as P
import HopfInvariantOne.Geometry.StableMilnorBarCoordinates as Bar
import HopfInvariantOne.Geometry.ActualBarWordSeparation as Basis
import HopfInvariantOne.Geometry.BoundedSyntheticSteenrodCompleteness as Stable
import HopfInvariantOne.Geometry.GradedStableMilnorBarCochains as G

module At (range : G.Cutoffs) (a b : ℕ) (α : BasisWord (suc a)) (β : BasisWord (suc b)) (t s : ℕ) where
  private
    u v : ℕ
    u = suc b + t
    v = suc a + u
    module S = G.In.At range s t using (Bar; lists; module P; module Sum)
    module T = G.In.At range (suc s) v using (Bar; lists; module Sum)
    module M = Nested.At range a b α β t using (fused)
    module B = P.At.Prefix.In range b β s t using (prefix; profile)
  module Cell (q : S.P.Profile) where
    module C = Product.At.In.Cell range s u a α (B.profile q) using (p; σ; tail; module M; computes)
    module U = Stable.InWindow (Bar.Slot.k C.σ) (suc (Bar.Slot.d C.σ)) (Bar.Slot.window C.σ) using (equivalence)
    coefficient : Bar.Slot.R.H C.σ .fst
    coefficient = U.equivalence .fst .fst (C.M.coefficient α β)
    term : AbGroupHom (Bar.Bar (S.lists q)) T.Bar
    term = compGroupHom ((coefficient ⊗_) , makeIsGroupHom (⊗DistR+⊗ {AGr = Bar.Slot.R.H C.σ} {BGr = Bar.Bar (S.lists q)} coefficient))
      (T.Sum.basis C.p)
    on-axis : (l : Basis.Labels (S.lists q)) → M.fused s .fst (S.Sum.basis q .fst (Basis.axis (S.lists q) l)) ≡ term .fst (Basis.axis (S.lists q) l)
    on-axis l = C.computes β l

  -- A global bar homomorphism obtained by tensoring every graded tail
  -- with the actual product coefficient of the two leading operations.
  by-coefficient : AbGroupHom S.Bar T.Bar
  by-coefficient = UP.⊕HIT→H-hom S.P.Profile S.Sum.Carrier S.Sum.structure T.Bar Cell.term
  abstract
    agrees : M.fused s ≡ by-coefficient
    agrees = Basis.Total.Into.separates range s t T.Bar (M.fused s) by-coefficient Cell.on-axis
  private
    module Inner = Action.At range b β t using (action; on-unit; prefix)
    module Outer = Action.At range a α u using (action; on-positive)
    module Source = FreeBar.In range t using (unit-leading)
    module Target = FreeBar.In range v using (positive-leading)
  -- This is the native composite on the whole unit summand. The single
  -- coefficient used by by-coefficient is the represented operation product.
  on-unit : (x : S.Bar .fst) → Outer.action s .fst (Inner.action s .fst (Source.unit-leading s .fst x)) ≡
    Target.positive-leading s .fst (by-coefficient .fst x)
  on-unit x = cong (Outer.action s .fst) (Inner.on-unit s x) ∙ Outer.on-positive s (Inner.prefix s .fst x)
    ∙ cong (Target.positive-leading s .fst) (cong (λ h → h .fst x) agrees)
