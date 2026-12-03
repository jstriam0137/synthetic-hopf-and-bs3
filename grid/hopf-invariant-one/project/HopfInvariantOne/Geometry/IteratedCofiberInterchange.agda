{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Geometry.IteratedCofiberInterchange where

-- Both orders of taking cofibers of the same specified square are
-- compared through one total cofiber.  All comparison maps are actual
-- pointed maps, with ambient computations and connecting equations.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Data.Sigma
open import Cubical.Data.Unit using (tt)
open import Cubical.HITs.Pushout.Base using (cofib∙; inl; inr; push)
open import Cubical.HITs.Pushout.Properties using (pushoutSwitchEquiv)
open import Cubical.HITs.Susp.Base using (north; south; merid; suspFun∙)
import HopfInvariantOne.Geometry.CofiberCounit as Cof
import HopfInvariantOne.Geometry.CofiberEquivalence as CofEquiv
import HopfInvariantOne.Geometry.TotalCofiberArrow as Arrow
import HopfInvariantOne.Geometry.TotalCofiberBoundary as Boundary

module Construction {ℓ : Level} {A B C D : Type ℓ}
  (f : A → B) (g : A → C) (u : B → D) (v : C → D)
  (square : (a : A) → u (f a) ≡ v (g a)) where

  module First = Arrow.Construction f g u v square
  module Second = Arrow.Construction g f v u (λ a → sym (square a))
  module FirstBoundary = Boundary.Construction f g u v square
  module SecondBoundary = Boundary.Construction g f v u (λ a → sym (square a))

  private
    switch-equivalence : First.P ≃ Second.P
    switch-equivalence = pushoutSwitchEquiv

    switch-square : (x : First.P)
      → First.attachment x ≡ Second.attachment (switch-equivalence .fst x)
    switch-square (inl b) = refl
    switch-square (inr c) = refl
    switch-square (push a k) = refl

    module Switch = CofEquiv.Construction First.attachment Second.attachment
      switch-equivalence (idEquiv D) switch-square

  first-order : cofib∙ First.attachment ≃∙ cofib∙ First.relative
  first-order = FirstBoundary.equivalence

  second-order : cofib∙ First.attachment ≃∙ cofib∙ Second.relative
  second-order = compEquiv∙ Switch.cofiberEquiv SecondBoundary.equivalence

  interchange : cofib∙ First.relative ≃∙ cofib∙ Second.relative
  interchange = compEquiv∙ (invEquiv∙ first-order) second-order

  first-ambient : (d : D) → ≃∙map first-order .fst (inr d) ≡ inr (inr d)
  first-ambient = FirstBoundary.comparison-ambient

  second-ambient : (d : D) → ≃∙map second-order .fst (inr d) ≡ inr (inr d)
  second-ambient = SecondBoundary.comparison-ambient

  interchange-ambient : (d : D)
    → ≃∙map interchange .fst (inr (inr d)) ≡ inr (inr d)
  interchange-ambient d =
    cong (≃∙map second-order .fst)
      (cong (invEq (first-order .fst)) (sym (first-ambient d))
        ∙ retEq (first-order .fst) (inr d))
    ∙ second-ambient d

  common-comparison : ≃∙map interchange ∘∙ ≃∙map first-order ≡ ≃∙map second-order
  common-comparison =
    ∘∙-assoc (≃∙map second-order) (≃∙map (invEquiv∙ first-order)) (≃∙map first-order)
    ∙ cong (≃∙map second-order ∘∙_) (≃∙→ret/sec∙ first-order .fst)
    ∙ ∘∙-idˡ (≃∙map second-order)

  first-connecting : Cof.connecting∙ First.relative ∘∙ ≃∙map first-order
    ≡ suspFun∙ First.collapse ∘∙ Cof.connecting∙ First.attachment
  first-connecting = FirstBoundary.connecting-square

  second-collapse : First.P → _
  second-collapse = Second.collapse ∘ switch-equivalence .fst

  private
    switch-boundary : Cof.connecting∙ Second.attachment ∘∙ ≃∙map Switch.cofiberEquiv
      ≡ suspFun∙ (switch-equivalence .fst) ∘∙ Cof.connecting∙ First.attachment
    switch-boundary = Cof.connecting-natural∙ First.attachment Second.attachment
      (switch-equivalence .fst) (idfun D) switch-square

    suspension-composite : suspFun∙ Second.collapse ∘∙ suspFun∙ (switch-equivalence .fst)
      ≡ suspFun∙ second-collapse
    suspension-composite = ΣPathP
      ((funExt λ { north → refl ; south → refl ; (merid x k) → refl })
        , sym (rUnit refl))

  second-connecting : Cof.connecting∙ Second.relative ∘∙ ≃∙map second-order
    ≡ suspFun∙ second-collapse ∘∙ Cof.connecting∙ First.attachment
  second-connecting =
    sym (∘∙-assoc (Cof.connecting∙ Second.relative) SecondBoundary.comparison
      (≃∙map Switch.cofiberEquiv))
    ∙ cong (_∘∙ ≃∙map Switch.cofiberEquiv) SecondBoundary.connecting-square
    ∙ ∘∙-assoc (suspFun∙ Second.collapse) (Cof.connecting∙ Second.attachment)
      (≃∙map Switch.cofiberEquiv)
    ∙ cong (suspFun∙ Second.collapse ∘∙_) switch-boundary
    ∙ sym (∘∙-assoc (suspFun∙ Second.collapse) (suspFun∙ (switch-equivalence .fst))
      (Cof.connecting∙ First.attachment))
    ∙ cong (_∘∙ Cof.connecting∙ First.attachment) suspension-composite

