{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.BoundedGradedCupColumns where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Data.Nat.Order using (_≤_)
open import Cubical.Data.Bool using (true; false)
open import Cubical.Data.FinSet.Base using (isFinOrd)
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.AbGroup.Instances.Pi using (ΠAbGroup)
open import Cubical.Algebra.Group.MorphismProperties using (makeIsGroupHom; compGroupEquiv)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomGr; coHom)
import Cubical.HITs.SetTruncation as ST
open import HopfInvariantOne.Algebra.AugmentedTensorContraction using (Scalars)
import HopfInvariantOne.Algebra.BoundedGradedLabelSlices as Graded
import HopfInvariantOne.Geometry.FiniteWeightedCupClassBasis as Basis
import HopfInvariantOne.Geometry.FiniteWeightedCupColumns as Build
import HopfInvariantOne.Geometry.FiniteExternalCupPowers as Cup

module At (Y : Type₀) (D : ℕ) (L : ℕ → Type₀) (orders : ∀ t → isFinOrd (L t)) where
  module G = Graded.At D L orders
  module On (rep : (i : G.All) → Y → EM ℤ/2 (G.weight i)) where
    module B = Build.At Y G.All G.enumeration G.weight rep
    module With (norm : ∀ i → B.Entry.C.Normal (G.weight i) (rep i)) where
      module C = Basis.At.With Y G.All G.enumeration G.weight rep (λ i → ST.∣ rep i ∣₂) (λ _ → refl) norm D
      Row : ℕ → AbGroup ℓ-zero
      Row t = ΠAbGroup {X = L t} (λ _ → Scalars)
      module From
        (chart : (t : ℕ) → t ≤ D → AbGroupEquiv (coHomGr t ℤ/2 Y) (Row t))
        (hit : ∀ t (b : t ≤ D) (i : L t) → chart t b .fst .fst ST.∣ rep (G.Row.slot t b i) ∣₂ i ≡ true)
        (miss : ∀ t (b : t ≤ D) (i j : L t) → ¬ (i ≡ j) → chart t b .fst .fst ST.∣ rep (G.Row.slot t b i) ∣₂ j ≡ false) where
        module In (t : ℕ) (b : t ≤ D) where
          module R = G.Row t b
          reindex : AbGroupEquiv (Row t) (C.V t)
          reindex .fst = isoToEquiv (iso (λ f v → f (Iso.inv R.rows v)) (λ g j → g (Iso.fun R.rows j))
            (λ g → funExt λ i → cong g (Iso.sec R.rows i)) (λ f → funExt λ j → cong f (Iso.ret R.rows j)))
          reindex .snd = makeIsGroupHom λ _ _ → refl
          read : AbGroupEquiv (coHomGr t ℤ/2 Y) (C.V t)
          read = compGroupEquiv (chart t b) reindex
          private
            entry : (i : L t) → C.value t (Iso.fun R.rows i) ≡ ST.∣ rep (R.slot i) ∣₂
            entry i = transportRefl ST.∣ rep (R.slot i) ∣₂
            value : (i j : L t) → read .fst .fst (C.value t (Iso.fun R.rows i)) (Iso.fun R.rows j)
              ≡ chart t b .fst .fst ST.∣ rep (R.slot i) ∣₂ j
            value i j = cong₂ (λ z k → chart t b .fst .fst z k) (entry i) (Iso.ret R.rows j)
            extend : (P : G.Slice t → Type₀) → ((i : L t) → P (Iso.fun R.rows i)) → (j : G.Slice t) → P j
            extend P h j = subst P (Iso.sec R.rows j) (h (Iso.inv R.rows j))
          selected : (i : G.Slice t) → read .fst .fst (C.value t i) i ≡ true
          selected = extend (λ i → read .fst .fst (C.value t i) i ≡ true) λ i → value i i ∙ hit t b i
          missing : (i j : G.Slice t) → ¬ (i .fst ≡ j .fst) → read .fst .fst (C.value t i) j ≡ false
          missing = extend (λ i → (j : G.Slice t) → ¬ (i .fst ≡ j .fst) → read .fst .fst (C.value t i) j ≡ false)
            λ i → extend (λ j → ¬ (R.slot i ≡ j .fst) → read .fst .fst (C.value t (Iso.fun R.rows i)) j ≡ false)
              λ j neq → value i j ∙ miss t b i j (λ p → neq (cong R.slot p))
        certificate : C.Previous
        C.Previous.chart certificate = In.read
        C.Previous.selected certificate = In.selected
        C.Previous.missing certificate = In.missing
        columns : (d : ℕ) → d ≤ D → Cup.Columns Y d
        columns d b = B.From.columns D (C.From.single certificate) d b
