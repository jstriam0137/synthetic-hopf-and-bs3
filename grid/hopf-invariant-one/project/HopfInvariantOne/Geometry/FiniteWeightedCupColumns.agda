{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.FiniteWeightedCupColumns where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Nat using (ℕ; _∸_; isSetℕ)
open import Cubical.Data.Nat.Order using (_≤_; ≤-trans; ∸-≤)
open import Cubical.Data.Fin.Base using (fone; fzero)
open import Cubical.Data.FinSet.Base using (isFinOrd)
open import Cubical.Data.Sigma using (Σ≡Prop)
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Instances.Pi using (ΠAbGroup)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.CommRing.Instances.IntMod using (ℤ/2Ring)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupEquiv; makeIsGroupHom)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHom; coHomGr)
import Cubical.HITs.SetTruncation as ST
import HopfInvariantOne.Algebra.FiniteWeightColumns as Cols
import HopfInvariantOne.Geometry.ExternalCupAlignedEntry as E
import HopfInvariantOne.Geometry.FiniteExternalCupReadBasis as Test
import HopfInvariantOne.Geometry.FiniteExternalCupPowers as Powers

module At (Y M : Type₀) (finite : isFinOrd M) (weight : M → ℕ) (rep : (m : M) → Y → EM ℤ/2 (weight m)) where
  module Entry = E.At Y ℤ/2Ring using (module C)
  Slice : ℕ → Type₀
  Slice t = Σ M (λ m → weight m ≡ t)
  Coeff : ℕ → AbGroup ℓ-zero
  Coeff t = ΠAbGroup {X = Slice t} (λ _ → ℤ/2)
  unit-class : ∀ {t} → Slice t → coHom t ℤ/2 Y
  unit-class (m , e) = subst (λ t → coHom t ℤ/2 Y) e ST.∣ rep m ∣₂
  record Basis (D : ℕ) : Type₀ where
    field
      normalized : (m : M) → Entry.C.Normal (weight m) (rep m)
      chart : (t : ℕ) → t ≤ D → AbGroupEquiv (coHomGr t ℤ/2 Y) (Coeff t)
      diagonal : (t : ℕ) (le : t ≤ D) (i : Slice t) → chart t le .fst .fst (unit-class i) i ≡ fone
      elsewhere : (t : ℕ) (le : t ≤ D) (i j : Slice t) → ¬ (i .fst ≡ j .fst) → chart t le .fst .fst (unit-class i) j ≡ fzero
  module From (D : ℕ) (data₀ : Basis D) (d : ℕ) (le : d ≤ D) where
    module C = Cols.At M finite weight d
    module G = Basis data₀
    module T = Test.At Y d C.count C.left C.right C.degree (λ i → rep (C.mask i)) using (module B; module In)
    module In (k : ℕ) (u : k ≤ d) where
      module I = C.In k u using (Label; slice; forward; to-degree)
      h = d ∸ k
      bound = ≤-trans (∸-≤ d k) le
      reindex : AbGroupEquiv (Coeff h) (ΠAbGroup {X = I.Label} (λ _ → ℤ/2))
      reindex .fst = isoToEquiv (iso (λ f j → f (I.forward j)) (λ f j → f (invEq I.slice j))
        (λ f → funExt λ j → cong f (retEq I.slice j)) (λ f → funExt λ j → cong f (secEq I.slice j)))
      reindex .snd = makeIsGroupHom (λ _ _ → refl)
      chart = compGroupEquiv (G.chart h bound) reindex
      module Check = T.In.With k u chart (λ v → I.to-degree (v .fst) (v .snd))
      hit : (i : I.Label) → Check.γ i .fst (Check.basic i) ≡ fone
      hit i = G.diagonal h bound (I.forward i)
      miss : (j i : I.Label) → ¬ (i .fst ≡ j .fst) → Check.γ j .fst (Check.basic i) ≡ fzero
      miss j i ne = G.elsewhere h bound (I.forward i) (I.forward j) λ e →
        ne (sym (retEq C.labels (i .fst)) ∙ cong (invEq C.labels) (Σ≡Prop (λ _ → Cubical.Data.Nat.Order.isProp≤) e) ∙ retEq C.labels (j .fst))
      verifies = Check.Reads.verifies hit miss
    columns : Powers.Columns Y d
    Powers.Columns.count columns = C.count
    Powers.Columns.left columns = C.left
    Powers.Columns.right columns = C.right
    Powers.Columns.degree columns = C.degree
    Powers.Columns.representatives columns i = rep (C.mask i)
    Powers.Columns.normalized columns i = G.normalized (C.mask i)
    Powers.Columns.basis columns = In.verifies
    abstract
      verified : isEquiv (T.B.Cup.Φ .fst)
      verified = Powers.Columns.spectrum columns
