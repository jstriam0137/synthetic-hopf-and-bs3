{-# OPTIONS --safe --cubical --guardedness #-}
module SyntheticGeometry.BS3.LowerGeometry.ExtensionWords where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Sigma
import Cubical.HITs.PropositionalTruncation as PT
open import Cubical.Algebra.Group.Base
open import Cubical.Algebra.Group.Morphisms
open import SyntheticGeometry.BS3.LowerGeometry.CentralExtensionData
open import SyntheticGeometry.BS3.LowerGeometry.ClassExtensionMorphism
import SyntheticGeometry.BS3.FiniteExtensions.TwoGeneratorWord as W

record Lifts {ℓG ℓE ℓA : Level} {G : Group ℓG}
  (e : ExtensionData G ℓE ℓA) (a c : G .fst) : Type (ℓ-max ℓG ℓE) where
  constructor lifts
  field
    first-lift second-lift : total e .fst
    over-first : proj e .fst first-lift ≡ a
    over-second : proj e .fst second-lift ≡ c
open Lifts public

module Reading {ℓG ℓE ℓA : Level} {G : Group ℓG}
  {e : ExtensionData G ℓE ℓA} {a c : G .fst} (s : Lifts e a c) where
  read : W.Word → total e .fst
  read = W.value (total e) (first-lift s) (second-lift s)
  has : W.Word → coeff e .fst → Type ℓE
  has w d = read w ≡ vert e .fst d
  over : (w : W.Word) → proj e .fst (read w) ≡ W.value G a c w
  over w = W.natural (proj e) (first-lift s) (second-lift s) w
    ∙ cong₂ (λ a c → W.value G a c w) (over-first s) (over-second s)
open Reading public

module Image {ℓG ℓH ℓE ℓF ℓA ℓB : Level} {G : Group ℓG} {H : Group ℓH}
  {e : ExtensionData G ℓE ℓA} {h : ExtensionData H ℓF ℓB} {j : GroupHom G H}
  (m : ExtensionMap e h j) {a c : G .fst} (s : Lifts e a c) where
  image : Lifts h (j .fst a) (j .fst c)
  image = lifts (map-total m .fst (first-lift s)) (map-total m .fst (second-lift s))
    (map-proj m (first-lift s) ∙ cong (j .fst) (over-first s))
    (map-proj m (second-lift s) ∙ cong (j .fst) (over-second s))
  image-has : (w : W.Word) (d : coeff e .fst) → has s w d → has image w (map-coeff m .fst d)
  image-has w d relation = sym (W.natural (map-total m) (first-lift s) (second-lift s) w)
    ∙ cong (map-total m .fst) relation ∙ map-vert m d

module Pull {ℓG ℓH ℓE ℓF ℓA ℓB : Level} {G : Group ℓG} {H : Group ℓH}
  {e : ExtensionData G ℓE ℓA} {h : ExtensionData H ℓF ℓB} {j : GroupHom G H}
  (m : ExtensionMap e h j)
  (lift-any : (a : G .fst) (y : total h .fst) → proj h .fst y ≡ j .fst a
    → PT.∥ Σ[ x ∈ total e .fst ] (proj e .fst x ≡ a) × (map-total m .fst x ≡ y) ∥₁)
  (detect : (v : total e .fst) (u : coeff e .fst) → proj e .fst v ≡ GroupStr.1g (G .snd)
    → map-total m .fst v ≡ vert h .fst (map-coeff m .fst u) → v ≡ vert e .fst u)
  (a c : G .fst) (s : Lifts h (j .fst a) (j .fst c)) where
  lift-words : PT.∥ Σ[ t ∈ Lifts e a c ]
    ((w : W.Word) (d : coeff e .fst) → W.value G a c w ≡ GroupStr.1g (G .snd)
      → has s w (map-coeff m .fst d) → has t w d) ∥₁
  lift-words = PT.rec PT.squash₁
    (λ { (x , px , kx) → PT.map
      (λ { (y , py , ky) → lifts x y px py , λ w d zero relation →
        detect (read (lifts {e = e} {a = a} {c = c} x y px py) w) d
          (over (lifts {e = e} {a = a} {c = c} x y px py) w ∙ zero)
          (W.natural (map-total m) x y w
            ∙ cong₂ (λ x y → W.value (total h) x y w) kx ky ∙ relation) })
      (lift-any c (second-lift s) (over-second s)) })
    (lift-any a (first-lift s) (over-first s))
