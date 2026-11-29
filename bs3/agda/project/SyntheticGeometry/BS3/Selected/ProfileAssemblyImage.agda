{-# OPTIONS --safe --cubical --guardedness #-}
module SyntheticGeometry.BS3.Selected.ProfileAssemblyImage where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.Transport
open import Cubical.Data.Sigma
import SyntheticGeometry.BS3.Selected.DependentReadingData as Data
import SyntheticGeometry.BS3.Selected.RelativeSquareMap as Square
import SyntheticGeometry.BS3.Selected.SquareRebaseInterchange as T
import SyntheticGeometry.BS3.Selected.SquareRebaseInterchangeImage as Image

private
  gather : ∀ {ℓ} {A : Type ℓ} {a b c d e f g : A}
    (p : a ≡ b) (q : b ≡ c) (r : c ≡ d) (s : d ≡ e)
    (t : e ≡ f) (u : f ≡ g)
    → (p ∙ q ∙ r ∙ s ∙ t) ∙ u ≡ (p ∙ q) ∙ r ∙ s ∙ t ∙ u
  gather p q r s t u =
    sym (assoc p (q ∙ r ∙ s ∙ t) u)
    ∙ cong (p ∙_) (sym (assoc q (r ∙ s ∙ t) u))
    ∙ cong (λ x → p ∙ q ∙ x) (sym (assoc r (s ∙ t) u))
    ∙ cong (λ x → p ∙ q ∙ r ∙ x) (sym (assoc s t u))
    ∙ assoc p q (r ∙ s ∙ t ∙ u)

module Source {ℓ ℓ′ : Level} {X : Type ℓ} {Y : Type ℓ′}
  (f : X → Y) {n s : X} {x x′ : T.Frame n s}
  {y′ : T.Frame (f n) (f s)} (u : x ≡ x′)
  (common : T.map f x′ ≡ y′) (cell : T.Fill x) where
  module D = Data.Family (T.Fill {n = f n} {s = f s})

  mapped = Square.map-square f cell
  combined = cong (T.map f) u ∙ common
  prefix : T.read f common (T.change u cell) ≡ T.change combined mapped
  prefix = cong (T.change common) (T.map-change f u cell)
    ∙ T.compose-change (cong (T.map f) u) common mapped

  module Ending {y : T.Frame (f n) (f s)} (i : T.map f x ≡ y) (v : y ≡ y′)
    {raw : T.Fill y} (reading : T.read f i cell ≡ raw)
    {final : T.Fill y′} (tail : T.change v raw ≡ final) where
    datum : D.Data (T.map f x , mapped) (y′ , final)
    datum = D.compose (i , reading) (v , tail)

    factor : (face : combined ≡ i ∙ v)
      → Image.image f u v i common face cell raw reading ∙ tail
        ≡ prefix ∙ cong (λ q → T.change q mapped) face ∙ snd datum
    factor face = gather (cong (T.change common) (T.map-change f u cell))
      (T.compose-change (cong (T.map f) u) common mapped)
      (cong (λ q → T.change q mapped) face)
      (substComposite T.Fill i v mapped) (cong (T.change v) reading) tail
