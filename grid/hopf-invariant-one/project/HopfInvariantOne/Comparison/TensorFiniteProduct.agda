{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Comparison.TensorFiniteProduct where

-- No infinite-product/tensor interchange is asserted.  For every finite
-- cardinal the literal pure-tensor coordinate homomorphism is invertible.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Equiv.Properties
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.HLevels
open import Cubical.Data.Sigma
open import Cubical.Data.Nat using (ℕ; zero; suc; tt)
open import Cubical.Data.Fin.Base using (Fin; fzero; fsuc; ¬Fin0)
import Cubical.Data.Empty as Empty
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.TensorProduct
open import Cubical.Algebra.AbGroup.Instances.DirectProduct
open import Cubical.Algebra.AbGroup.Instances.Pi
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import HopfInvariantOne.Comparison.TensorEquivalences using (hom-ext)
import HopfInvariantOne.Comparison.TensorEquivalences as Tensor
import HopfInvariantOne.Comparison.TensorProductDistribution as Distribution

FiniteProduct : ∀ {ℓ} → ℕ → AbGroup ℓ → AbGroup ℓ
FiniteProduct n G = ΠAbGroup {X = Fin n} (λ _ → G)

module Split {ℓ : Level} (G : AbGroup ℓ) (n : ℕ) where

  split-iso : Iso (FiniteProduct (suc n) G .fst)
    (G .fst × FiniteProduct n G .fst)
  split-iso .Iso.fun f = (f fzero , λ j → f (fsuc j))
  split-iso .Iso.inv (x , f) (zero , p) = x
  split-iso .Iso.inv (x , f) (suc k , p) = f (k , p)
  split-iso .Iso.sec (x , f) = refl
  split-iso .Iso.ret f = funExt λ { (zero , tt) → refl ; (suc k , p) → refl }

  equivalence : AbGroupEquiv (FiniteProduct (suc n) G)
    (AbDirProd G (FiniteProduct n G))
  equivalence .fst = isoToEquiv split-iso
  equivalence .snd = makeIsGroupHom λ _ _ → refl

module Construction {ℓA ℓB : Level} (A : AbGroup ℓA) (B : AbGroup ℓB) where

  canonical : (n : ℕ) → AbGroupHom (A ⨂ FiniteProduct n B)
    (FiniteProduct n (A ⨂ B))
  canonical n = ⨂→AbGroup-elim-hom (FiniteProduct n (A ⨂ B))
    (λ (a , v) j → a ⊗ v j)
    (λ a v w → funExt λ j → ⊗DistR+⊗ a (v j) (w j))
    (λ a a' v → funExt λ j → ⊗DistL+⊗ a a' (v j))
    refl

  private
    empty-source-contractible : isContr (A ⨂₁ FiniteProduct 0 B)
    empty-source-contractible .fst = 0⊗
    empty-source-contractible .snd x = sym (vanishes x)
      where
      vanishes : (x : A ⨂₁ FiniteProduct 0 B) → x ≡ 0⊗
      vanishes = ⊗elimProp (λ _ → ⊗squash _ _)
        (λ a v → cong (_⊗_ {AGr = A} {BGr = FiniteProduct 0 B} a)
          (funExt λ j → Empty.rec (¬Fin0 j)) ∙ ⊗AnnihilR a)
        (λ x y px py → cong₂ _+⊗_ px py ∙ +⊗IdL 0⊗)

    empty-target-contractible : isContr (FiniteProduct 0 (A ⨂ B) .fst)
    empty-target-contractible .fst j = Empty.rec (¬Fin0 j)
    empty-target-contractible .snd f = funExt λ j → Empty.rec (¬Fin0 j)

  recursive-equivalence : (n : ℕ) → AbGroupEquiv (A ⨂ FiniteProduct n B)
    (FiniteProduct n (A ⨂ B))
  recursive-equivalence zero .fst = canonical zero .fst ,
    isEquivFromIsContr (canonical zero .fst) empty-source-contractible
      empty-target-contractible
  recursive-equivalence zero .snd = canonical zero .snd
  recursive-equivalence (suc n) = compGroupEquiv
    (Tensor.Equivalence.equivalence idGroupEquiv (Split.equivalence B n))
    (compGroupEquiv (Distribution.Construction.equivalence A B (FiniteProduct n B))
      (compGroupEquiv (GroupEquivDirProd idGroupEquiv (recursive-equivalence n))
        (invGroupEquiv (Split.equivalence (A ⨂ B) n))))

  recursive-pure : (n : ℕ) (a : A .fst) (v : Fin n → B .fst)
    → recursive-equivalence n .fst .fst (a ⊗ v) ≡ (λ j → a ⊗ v j)
  recursive-pure zero a v = funExt λ j → Empty.rec (¬Fin0 j)
  recursive-pure (suc n) a v = funExt λ
    { (zero , tt) → refl
    ; (suc k , p) → funExt⁻ (recursive-pure n a (λ j → v (fsuc j))) (k , p)
    }

  canonical-is-equivalence : (n : ℕ) → isEquiv (canonical n .fst)
  canonical-is-equivalence n = subst isEquiv
    (funExt (hom-ext (GroupEquiv→GroupHom (recursive-equivalence n))
      (canonical n) (recursive-pure n)))
    (recursive-equivalence n .fst .snd)

  equivalence : (n : ℕ) → AbGroupEquiv (A ⨂ FiniteProduct n B)
    (FiniteProduct n (A ⨂ B))
  equivalence n .fst = canonical n .fst , canonical-is-equivalence n
  equivalence n .snd = canonical n .snd

  pure-coordinate : (n : ℕ) (a : A .fst) (v : Fin n → B .fst) (j : Fin n)
    → equivalence n .fst .fst (a ⊗ v) j ≡ a ⊗ v j
  pure-coordinate n a v j = refl

pointwise-equivalence : ∀ {ℓA ℓB} {A : AbGroup ℓA} {B : AbGroup ℓB}
  (n : ℕ) (e : AbGroupEquiv A B)
  → AbGroupEquiv (FiniteProduct n A) (FiniteProduct n B)
pointwise-equivalence n e .fst = equivΠCod λ j → e .fst
pointwise-equivalence n e .snd = makeIsGroupHom λ f g →
  funExt λ j → IsGroupHom.pres· (e .snd) (f j) (g j)

