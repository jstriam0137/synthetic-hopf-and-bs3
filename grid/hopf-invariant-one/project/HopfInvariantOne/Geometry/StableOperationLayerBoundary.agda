{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.StableOperationLayerBoundary where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; suc; _+_; isSetℕ)
open import Cubical.Data.Nat.Order using (_<_; ≤-trans; ≤-sucℕ; isProp≤)
open import Cubical.Data.Sigma using (Σ-syntax; ΣPathP)
open import Cubical.Data.List.Base using ([]; _∷_)
open import Cubical.Data.Bool using (true; false)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRed; coHomRedGr)
open import HopfInvariantOne.Geometry.SteenrodConnecting using (SqRed⁺)
open import HopfInvariantOne.Geometry.CofiberCounit using (module PointedArrow)
import HopfInvariantOne.Algebra.AdmissibleWords as W
import HopfInvariantOne.Algebra.AdemRewriting as A
import HopfInvariantOne.Geometry.StableMilnorChangeOfBasis as Op
import HopfInvariantOne.Geometry.StableOperationWordAction as V
import HopfInvariantOne.Geometry.StableReducedOperationAction as Act
import HopfInvariantOne.Geometry.StableReducedWordInclusion as Word
import HopfInvariantOne.Geometry.ReducedSquaresIntoTotal as Red
import HopfInvariantOne.Geometry.GradedSquareSpan as G
import HopfInvariantOne.Geometry.SteenrodLayerRealization as Layers

private
  module Tagged (X : Pointed₀) where
    H = λ (d : ℕ) → coHomRed d ℤ/2 X
    Total = Σ ℕ H
    square : ℕ → Total → Total
    square i (d , u) = d + i , SqRed⁺ d i u
    word : W.Word → Total → Total
    word w (d , u) = Red.output d w , Red.At.reduced-word X d w u
    named : (d e : ℕ) (j : A.BasisWord e) (u : H d) →
      word (j .fst) (d , u) ≡ (d + e , Word.At.Data.word X d (j .fst) u e (j .snd .snd))
    named d e j u = ΣPathP (p , subst-filler H p (Red.At.reduced-word X d (j .fst) u))
      where p = Word.output-degree d (j .fst) ∙ cong (d +_) (j .snd .snd)
    at-degree : (d : ℕ) (u v : H d) → Path Total (d , u) (d , v) → u ≡ v
    at-degree d u v p = subst (λ q → PathP (λ i → H (q i)) u v) (isSetℕ d d (cong fst p) refl) (λ i → p i .snd)

module On {X Y : Pointed₀} (D : G.SquareMap (Layers.CohomologySquares X) (G.shift (Layers.CohomologySquares Y))) where
  private
    module F = G.SquareMap D
    module S = Tagged X
    module T = Tagged Y
    lift-total : S.Total → T.Total
    lift-total (d , u) = suc d , F.component d .fst u
    commutes-word : (w : W.Word) (d : ℕ) (u : coHomRed d ℤ/2 X) →
      lift-total (S.word w (d , u)) ≡ T.word w (lift-total (d , u))
    commutes-word [] d u = refl
    commutes-word (i ∷ w) d u = ΣPathP (refl , F.commutes (Red.output d w) i (Red.At.reduced-word X d w u))
      ∙ cong (T.square i) (commutes-word w d u)
  module In (k e : ℕ) (small : e < suc k) (next : e < suc (suc k)) (x : coHomRed (suc k) ℤ/2 X) where
    private
      n = suc k
      Dx = F.component n .fst x
      module I = V.At k e small using (module On; module Basis)
      module O = V.At (suc k) e next using (module On; module Basis)
      H = coHomRedGr (suc (n + e)) ℤ/2 Y
      module B = Op.At.Sum e using (basis; hom-agreement)
      lhs = compGroupHom (I.On.evaluation X x) (F.component (n + e))
      rhs = O.On.evaluation Y Dx
      on-word : (j : A.BasisWord e) → lhs .fst (B.basis j .fst true) ≡ rhs .fst (B.basis j .fst true)
      on-word j = cong (F.component (n + e) .fst) (I.Basis.acts j X x)
        ∙ T.at-degree (suc (n + e)) _ _ (cong lift-total (sym (S.named n e j x))
           ∙ commutes-word (j .fst) n x ∙ T.named (suc n) e j Dx)
        ∙ sym (O.Basis.acts j Y Dx)
      on : (j : A.BasisWord e) (v : _) → lhs .fst (B.basis j .fst v) ≡ rhs .fst (B.basis j .fst v)
      on j true = on-word j
      on j false = IsGroupHom.pres1 (compGroupHom (B.basis j) lhs .snd)
        ∙ sym (IsGroupHom.pres1 (compGroupHom (B.basis j) rhs .snd))
    abstract
      linear : (b : Op.At.Free e .fst) →
        F.component (n + e) .fst (Act.At.On.action k e small b X .fst x)
        ≡ Act.At.On.action (suc k) e next b Y .fst Dx
      linear = B.hom-agreement H lhs rhs on

module Actual {A B C : Pointed₀} (f : A →∙ B) (g : B →∙ C) =
  On (Layers.layer-map f g) using (module In)
