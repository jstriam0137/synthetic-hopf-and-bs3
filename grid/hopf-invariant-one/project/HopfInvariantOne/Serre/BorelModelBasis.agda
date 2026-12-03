{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Serre.BorelModelBasis where

-- Natural-coordinate basis for the model's homogeneous group and
-- explicit rank-one unit entry on every page.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Equiv
open import Cubical.Data.Nat using (ℕ; isSetℕ)
open import Cubical.Data.Int using (injPos; isSetℤ)
open import Cubical.Data.Sigma
open import Cubical.Data.Unit using (Unit; tt)
open import Cubical.Data.List using (List)
open import Cubical.Data.Bool using (true)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.MorphismProperties
import HopfInvariantOne.Algebra.DirectSumEquivalences as R
import HopfInvariantOne.Serre.BorelFiniteTensor as F
import HopfInvariantOne.Serre.BorelModelSequence as M
import HopfInvariantOne.Serre.BorelModelConvergence as Limit
import HopfInvariantOne.Serre.BorelTensorBasis as B
import HopfInvariantOne.Serre.BorelTensorDegrees as T
open import HopfInvariantOne.Serre.BorelGrading using (Grading; origin)
import HopfInvariantOne.Serre.BorelHomogeneousBasis as H

module At (t : ℕ) (as : List ℕ) where
  module E = M.Construction as using (module P)
  module G = Grading (T.grade t as)
  Index : M.NN → Type₀
  Index c = Σ[ i ∈ G.Ix ] M.coord t as i ≡ c
  module Basis (c : M.NN) where
    module Z = H.At (T.grade t as) (F.Page.C.double-zero t as) (M.embed c)
    to-graded : Index c → Z.Index
    to-graded z = z .fst , M.nonnegative t as (z .fst) ∙ cong M.embed (z .snd)
    to-natural : Z.Index → Index c
    to-natural z = z .fst , ΣPathP (injPos (cong fst path) , injPos (cong snd path))
      where path = sym (M.nonnegative t as (z .fst)) ∙ z .snd
    indices : Index c ≃ Z.Index
    indices = isoToEquiv (iso to-graded to-natural
      (λ _ → Σ≡Prop (λ _ → isSet× isSetℤ isSetℤ _ _) refl)
      (λ _ → Σ≡Prop (λ _ → isSet× isSetℕ isSetℕ _ _) refl))
    private module Re = R.Reindex (Index c) Z.Index indices B.S
    equivalence : AbGroupEquiv (B.Free (Index c)) (E.P.Entry t (M.embed c))
    equivalence = compGroupEquiv Re.equivalence Z.equivalence
    on-word : ∀ z → equivalence .fst .fst (B.basis (Index c) z .fst true) .fst ≡ G.elem (z .fst)
    on-word z = Z.on-basis (indices .fst z)

  unique-unit : Unit ≃ Index (0 , 0)
  unique-unit = isoToEquiv (iso (λ _ → Limit.unit-word t as , Limit.word-unit t as) (λ _ → tt)
    (λ z → Σ≡Prop (λ _ → isSet× isSetℕ isSetℕ _ _) (sym (Limit.word-unique t as (z .fst) (z .snd))))
    (λ { tt → refl }))
  private module UnitRe = R.Reindex Unit (Index (0 , 0)) unique-unit B.S
  scalar-entry : AbGroupEquiv B.S (E.P.Entry t origin)
  scalar-entry = compGroupEquiv (invGroupEquiv (R.Singleton.equivalence B.S))
    (compGroupEquiv UnitRe.equivalence (Basis.equivalence (0 , 0)))
  on-one : scalar-entry .fst .fst true .fst ≡ G.elem (Limit.unit-word t as)
  on-one = Basis.on-word (0 , 0) (unique-unit .fst tt)
