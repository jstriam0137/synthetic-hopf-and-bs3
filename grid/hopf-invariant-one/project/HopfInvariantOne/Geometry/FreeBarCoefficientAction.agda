{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.FreeBarCoefficientAction where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Data.Bool using (true)
import Cubical.Data.FinData.Base as F
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Instances.Hom using (HomAbGroup)
open import Cubical.Algebra.AbGroup.Properties using (addGroupHom)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (makeIsGroupHom; compGroupHom)
open import HopfInvariantOne.Algebra.AdemRewriting using (BasisWord)
import HopfInvariantOne.Geometry.BarCoefficientPrefixLinearity as P
import HopfInvariantOne.Geometry.ActualOperationFreeBar as Bar
import HopfInvariantOne.Geometry.ActualOperationBarChains as Ch
import HopfInvariantOne.Geometry.FreeBarPositiveOperationChain as Action
import HopfInvariantOne.Geometry.ActualBarWordSeparation as Basis
import HopfInvariantOne.Geometry.GradedStableMilnorBarCochains as G
import HopfInvariantOne.Geometry.StableOperationGradedProduct as Op

private
  evaluate : {A B : AbGroup ℓ-zero} (x : A .fst) → AbGroupHom (HomAbGroup A B) B
  evaluate x = (λ f → f .fst x) , makeIsGroupHom (λ _ _ → refl)

module At (range : G.Cutoffs) (a t s : ℕ) where
  private
    v : ℕ
    v = suc a + t
    operations : AbGroup ℓ-zero
    operations = Op.Operations (suc a)
    module S = Bar.In range t using (B; free-leading; unit-leading; positive-leading)
    module T = Bar.In range v using (B; free-leading; positive-leading)
    module U = AbGroupStr (T.B (suc s) .snd)
    module V = AbGroupStr (T.free-leading s .snd)
    module X = AbGroupStr (S.free-leading s .snd)
    module SG (k : ℕ) = AbGroupStr (S.B k .snd)
    module R (n : ℕ) = P.At range a t n using (coefficients; on-basis)
    module D (θ : BasisWord (suc a)) = Action.At range a θ t using (action; prefix; merge; on-unit; on-positive)
    module Free = Basis.Head.F (G.In.slot range a) using (basis)
    first : AbGroupHom (T.B (suc (suc s))) (T.B (suc s))
    first = Ch.At.face range (suc s) v F.zero

  -- The coefficient variable ranges over the entire vector space of
  -- operations, and the input can have both unit and positive parts.
  acts-on : S.free-leading s .fst → AbGroupHom operations (T.free-leading s)
  acts-on (x , y) = compGroupHom (addGroupHom operations (T.B (suc s))
    (compGroupHom (R.coefficients s) (evaluate x))
    (compGroupHom (R.coefficients (suc s)) (compGroupHom (evaluate y) first))) (T.positive-leading s)

  on-basis : (θ : BasisWord (suc a)) (z : S.free-leading s .fst) →
    acts-on z .fst (Free.basis θ .fst true) ≡ D.action θ s .fst z
  on-basis θ (x , y) = cong (T.positive-leading s .fst) (cong₂ U._+_
    (cong (λ h → h .fst x) (R.on-basis s θ))
    (cong (λ h → first .fst (h .fst y)) (R.on-basis (suc s) θ)))
    ∙ IsGroupHom.pres· (T.positive-leading s .snd) (D.prefix θ s .fst x) (D.merge θ s .fst y)
    ∙ cong₂ V._+_ (sym (D.on-unit θ s x)) (sym (D.on-positive θ s y))
    ∙ sym (IsGroupHom.pres· (D.action θ s .snd) (S.unit-leading s .fst x) (S.positive-leading s .fst y))
    ∙ cong (D.action θ s .fst) both
    where
    both : X._+_ (S.unit-leading s .fst x) (S.positive-leading s .fst y) ≡ (x , y)
    both i = SG.+IdR s x i , SG.+IdL (suc s) y i
