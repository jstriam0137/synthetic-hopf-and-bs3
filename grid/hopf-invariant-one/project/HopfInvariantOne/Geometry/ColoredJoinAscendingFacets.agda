{-# OPTIONS --safe --cubical --guardedness #-}
module HopfInvariantOne.Geometry.ColoredJoinAscendingFacets where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Nat.Base using (ℕ; zero; suc)
import Cubical.Data.FinData.Base as F
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Instances.Pi using (ΠAbGroup)
open import Cubical.Algebra.Group.MorphismProperties using (makeIsGroupHom)
open import HopfInvariantOne.Algebra.ColoredMarkedGaps using (Subset)
open import HopfInvariantOne.Geometry.ColoredJoinParameterCells using (Label)
import HopfInvariantOne.Geometry.ColoredJoinParameterFaces as G
import HopfInvariantOne.Geometry.ColoredJoinMarkedSubsets as Ord
import HopfInvariantOne.Geometry.ColoredJoinFiniteFaceMatrix as Matrix

module Sum (V : AbGroup ℓ-zero) where
  module S = Matrix.Sum V
  open AbGroupStr (V .snd) using (_+_; +IdL; +IdR; +Comm; +Assoc)
  agree : ∀ n (f g : F.Fin n → V .fst) → (∀ i → f i ≡ g i) → S.total n f ≡ S.total n g
  agree n f g p = cong (S.total n) (funExt p)
  snoc : ∀ n f → S.total (suc n) f ≡ S.total n (λ i → f (F.weakenFin i)) + f (F.fromℕ n)
  snoc zero f = +IdR _ ∙ sym (+IdL _)
  snoc (suc n) f = cong (f F.zero +_) (snoc n (λ i → f (F.suc i))) ∙ +Assoc _ _ _
  ascending : ∀ n f → S.total n (λ i → f (G.position i)) ≡ S.total n f
  ascending zero f = refl
  ascending (suc n) f = cong (f (F.fromℕ n) +_) (ascending n (λ i → f (F.weakenFin i)))
    ∙ +Comm _ _ ∙ sym (snoc n f)

module Rows (m s : ℕ) where
  module E = Iso (Ord.labels-subsets m s)
  module U = Iso (Ord.labels-subsets m (suc s))
  reindex : (V : AbGroup ℓ-zero) → AbGroupEquiv
    (ΠAbGroup {X = Label m s} (λ _ → V)) (ΠAbGroup {X = Subset m (suc s)} (λ _ → V))
  reindex V .fst = isoToEquiv (iso (λ f a → f (E.inv a)) (λ g u → g (E.fun u))
    (λ g → funExt (λ a → cong g (E.sec a))) (λ f → funExt (λ u → cong f (E.ret u))))
  reindex V .snd = makeIsGroupHom (λ _ _ → refl)

  selected : (a : Subset m (suc (suc s))) (i : F.Fin (suc (suc s)))
    → G.selected (U.inv a) i .fst ≡ E.inv (Ord.drop-vertex a (G.position i))
  selected a i = sym (E.ret (G.selected (U.inv a) i .fst))
    ∙ cong E.inv (sym (Ord.deletion-subset (G.selected (U.inv a) i .snd))
      ∙ cong (λ t → Ord.drop-vertex t (G.position i)) (U.sec a))

  -- Transport the newest-first geometric sum to the exact ascending
  -- color subsets, for every family of coefficient face maps.
  matrix : (X V : AbGroup ℓ-zero) (f : Label m s → X .fst)
    (T : F.Fin (suc (suc s)) → X .fst → V .fst) (a : Subset m (suc (suc s)))
    → Matrix.Sum.total V (suc (suc s)) (λ i → T (G.position i) (f (G.selected (U.inv a) i .fst)))
    ≡ Matrix.Sum.total V (suc (suc s)) (λ j → T j (f (E.inv (Ord.drop-vertex a j))))
  matrix X V f T a = Sum.agree V (suc (suc s)) _ _ (λ i → cong (λ u → T (G.position i) (f u)) (selected a i))
    ∙ Sum.ascending V (suc (suc s)) (λ j → T j (f (E.inv (Ord.drop-vertex a j))))
