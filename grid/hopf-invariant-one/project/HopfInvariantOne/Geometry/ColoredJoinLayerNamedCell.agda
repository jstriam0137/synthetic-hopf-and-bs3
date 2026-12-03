{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.ColoredJoinLayerNamedCell where
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.GroupoidLaws using (rUnit)
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.Data.Sigma using (ΣPathP)
import HopfInvariantOne.Geometry.ColoredJoinParameterCells as L
import HopfInvariantOne.Geometry.ColoredJoinTotalLayerCells as Cells

private
  abstract
    three : {A B C D : Type₀} (f : A → B) (g : B → C) (h : C → D) (a : A)
      → Path ((A , a) →∙ (D , h (g (f a)))) ((h , refl) ∘∙ ((g , refl) ∘∙ (f , refl))) ((λ x → h (g (f x))) , refl)
    three f g h a = ΣPathP (refl , sym (rUnit _) ∙ cong (cong h) (sym (rUnit refl)))

module At (B : Type₀) (b₀ : B) (m s : ℕ) (t : L.Label m (suc s)) where
  private module C = Cells.At B b₀ m s t using (module Cell; module X; module Row; module Extra; is-actual)
  abstract
    named : ≃∙map C.X.normalized ∘∙ (C.Row.local t ∘∙ ≃∙map C.Extra.remove) ≡ C.Cell.cell-map
    named = three (C.Extra.remove .fst .fst) (C.Row.local t .fst) (C.X.normalized .fst .fst) _
      ∙ C.is-actual
