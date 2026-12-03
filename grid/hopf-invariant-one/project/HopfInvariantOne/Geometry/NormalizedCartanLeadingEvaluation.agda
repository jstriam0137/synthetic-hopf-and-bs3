{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.NormalizedCartanLeadingEvaluation where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Data.Bool using (false)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.TensorProduct using (_⨂_; _⊗_; inducedHom⨂; ⊗AnnihilL; ⊗AnnihilR)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (makeIsGroupHom; compGroupHom; trivGroupHom)
open import HopfInvariantOne.Algebra.AugmentedTensorContraction using (Scalars)
import HopfInvariantOne.Comparison.TensorEquivalences as Tensor
import HopfInvariantOne.Geometry.StableOperationGradedProduct as Op
import HopfInvariantOne.Geometry.GradedStableMilnorBarCochains as G
import HopfInvariantOne.Geometry.ActualOperationFreeBar as F
import HopfInvariantOne.Geometry.StableOperationCartanCoproduct as Cartan
import HopfInvariantOne.Geometry.NativeGradedBarEvaluation as Bar
import HopfInvariantOne.Geometry.FreeBarCartanLeadingAction as Action
import HopfInvariantOne.Geometry.FreeBarCupEvaluation as Cup
import HopfInvariantOne.Algebra.MilnorBigraded as BG
import HopfInvariantOne.Geometry.GradedActualBarCup as Pair

module In (range : G.Cutoffs) where
  module Row (s : ℕ) where
    private module B = Bar.At range s using (Total; V; Y; eval; positive)
    reduced : ℕ → AbGroup ℓ-zero
    reduced t = F.In.B range t s
    project : (t : ℕ) → AbGroupHom (B.Y t) (reduced t)
    project t = fst , makeIsGroupHom (λ _ _ → refl)
    private
      killed : B.Total → Type₀
      killed (t , v) = project t .fst v ≡ AbGroupStr.0g (reduced t .snd)
    positive : (g i : ℕ) (a : Op.Operations (suc i) .fst) (z : B.V g) →
      project (g + suc i) .fst (B.eval g (suc i) z .fst a) ≡ AbGroupStr.0g (reduced (g + suc i) .snd)
    positive g i a z = subst killed (sym (B.positive g i a z)) refl
    reads-zero : (g i : ℕ) (a : Op.Operations (suc i) .fst) (z : B.V g)
      (x : BG.N (g + suc i) s .fst) →
      Cup.In.Term.E.chart range s (g + suc i) .fst .fst x .fst .fst (B.eval g (suc i) z .fst a) ≡ false
    reads-zero g i a z x = T.evaluate x _ ∙ cong (u .fst) (positive g i a z) ∙ IsGroupHom.pres1 (u .snd)
      where
      module T = Cup.In.Term range s (g + suc i)
      u : AbGroupHom (reduced (g + suc i)) Scalars
      u = T.E.C.comparison .fst .fst x
  module PairOf (p q g h i j : ℕ) (z : Bar.At.V range p g) (w : Bar.At.V range q h) where
    private
      module L = Row p
      module R = Row q
      module A = Action.In.Pair range p q g h i j
    Target = L.reduced (g + i) ⨂ R.reduced (h + j)
    projection : AbGroupHom A.Target Target
    projection = inducedHom⨂ (L.project (g + i)) (R.project (h + j))
    reduced-split : AbGroupHom (Op.Operations (i + j)) Target
    reduced-split = compGroupHom (A.On.split z w) projection
    private
      underlying : AbGroupHom (Op.Operations i ⨂ Op.Operations j) Target
      underlying = compGroupHom (A.On.act z w) projection
      l : (d : ℕ) → Op.Operations d .fst → L.reduced (g + d) .fst
      l d u = L.project (g + d) .fst (Bar.At.eval range p g d z .fst u)
      r : (d : ℕ) → Op.Operations d .fst → R.reduced (h + d) .fst
      r d v = R.project (h + d) .fst (Bar.At.eval range q h d w .fst v)
      tensor = _⊗_ {AGr = L.reduced (g + i)} {BGr = R.reduced (h + j)}
    left-positive : (k : ℕ) → i ≡ suc k → (a : Op.Operations (i + j) .fst) → reduced-split .fst a ≡ AbGroupStr.0g (Target .snd)
    left-positive k eq a = Tensor.hom-ext underlying trivGroupHom (λ u v → cong (λ x → tensor x (r j v)) (zero-left u)
      ∙ ⊗AnnihilL {AGr = L.reduced (g + i)} {BGr = R.reduced (h + j)} (r j v)) (Cartan.At.coproduct i j .fst a)
      where
      Pred = λ d → (u : Op.Operations d .fst) → l d u ≡ AbGroupStr.0g (L.reduced (g + d) .snd)
      zero-left : Pred i
      zero-left = subst Pred (sym eq) (λ u → L.positive g k u z)
    right-positive : (k : ℕ) → j ≡ suc k → (a : Op.Operations (i + j) .fst) → reduced-split .fst a ≡ AbGroupStr.0g (Target .snd)
    right-positive k eq a = Tensor.hom-ext underlying trivGroupHom (λ u v → cong (tensor (l i u)) (zero-right v)
      ∙ ⊗AnnihilR {AGr = L.reduced (g + i)} {BGr = R.reduced (h + j)} (l i u)) (Cartan.At.coproduct i j .fst a)
      where
      Pred = λ d → (v : Op.Operations d .fst) → r d v ≡ AbGroupStr.0g (R.reduced (h + d) .snd)
      zero-right : Pred j
      zero-right = subst Pred (sym eq) (λ v → R.positive h k v w)
