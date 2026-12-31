{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module FifteenSurvival where

-- Read a product by η and the fourfold double in the same
-- quotient. The first is seen at filtration five. The second
-- comes from filtration eight and is invisible to that test.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Group.Base using (π'; π'∘∙Hom)
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupHom; isInKer; isInjective)
open import BinaryTowerLES using (V; module Op)
open import TowerEstimate using (Separated)
open import DivisibleKernel using (Divides)
open import CyclicDyadicPair using (Independent)
open import StableTower
open import StableStems.ClassicalLow using (first)
open import StemSeven.Cyclic120 using (module Chart)
import AdamsDoubleReadout as Read
import StableTimeline
import FifteenDoubles
import FifteenLongClass
open ST using (∣_∣₂)
open IsGroupHom

Conclusion : {G : Group₀} → GroupHom (V 60 (S₊∙ 46)) G → S₊∙ 61 →∙ S₊∙ 60 → Type
Conclusion {G} f η = T.∥ Σ[ x ∈ fst G ] Σ[ u ∈ (S₊∙ 60 →∙ S₊∙ 46) ]
  Independent G 4 0 x (fst f ∣ u ∘∙ η ∣₂) ∥₁

private
  module A = Read.At 59 using (Hit)
  module B = Op (V 60 (S₊∙ 60))
  abstract
    binary : (h : S₊∙ 61 →∙ S₊∙ 60) → B.twice ∣ h ∣₂ ≡ B.1g
    binary h = cong (∣ h ∣₂ B.·_) (sym (GroupStr.·IdR (snd (V 60 (S₊∙ 60))) ∣ h ∣₂))
      ∙ Chart.period 1 _ (first 57) ∣ h ∣₂

    product-two : {G : Group₀} (f : GroupHom (V 60 (S₊∙ 46)) G)
      (u : S₊∙ 60 →∙ S₊∙ 46) (η : S₊∙ 61 →∙ S₊∙ 60) →
      Op.twice G (fst f ∣ u ∘∙ η ∣₂) ≡ Op.1g G
    product-two f u η = sym (pres· (snd f) ∣ u ∘∙ η ∣₂ ∣ u ∘∙ η ∣₂)
      ∙ cong (fst f) (sym (pres· (snd (π'∘∙Hom 60 u)) ∣ η ∣₂ ∣ η ∣₂)
        ∙ cong (fst (π'∘∙Hom 60 u)) (binary η) ∙ pres1 (snd (π'∘∙Hom 60 u)))
      ∙ pres1 (snd f)

module Over (t : T₁₂) where
  open StableTimeline.Over t using
    (X₀; module B₀; module B₁; module B₂; module B₃; X₄; module B₄; X₅; module C₅; module B₆; h₁)
  private module D = FifteenDoubles.Over t
  module R = C₅.Axis (5 , tt) using (r)
  Product : S₊∙ 61 →∙ S₊∙ 60 → Type
  Product η = T.∥ Σ[ u ∈ (S₊∙ 60 →∙ X₄) ] Σ[ v ∈ (S₊∙ 61 →∙ X₅) ]
    (¬ isInKer R.r ∣ v ∣₂) × (B₄.S.projection ∘∙ v ≡ u ∘∙ η) ∥₁

  module At {G : Group₀} (f : GroupHom (V 60 X₀) G) (d : Divides f) (sep : Separated f)
    (m₂ : isInjective (B₂.proj 60)) (m₆ : isInjective (B₆.proj 60)) where
    private
      module L = FifteenLongClass.Over.ReadIn t f d sep m₂ m₆
        using (different; f₅; live; long; order; sees₅)
      open B₀.S using () renaming (projection to p₀)
      open B₁.S using () renaming (projection to p₁)
      open B₂.S using () renaming (projection to p₂)
      open B₃.S using () renaming (projection to p₃)
      open B₄.S using () renaming (projection to p₄)
      down : {X : Pointed₀} → (X →∙ X₄) → (X →∙ X₀)
      down u = p₀ ∘∙ (p₁ ∘∙ (p₂ ∘∙ (p₃ ∘∙ u)))

      abstract
        square : (η : S₊∙ 61 →∙ S₊∙ 60) (u : S₊∙ 60 →∙ X₄) (v : S₊∙ 61 →∙ X₅) →
          p₄ ∘∙ v ≡ u ∘∙ η → fst L.f₅ ∣ v ∣₂ ≡ fst f ∣ down u ∘∙ η ∣₂
        square η u v e = cong (λ z → fst f ∣ z ∣₂)
          (cong down e
          ∙ cong (λ z → p₀ ∘∙ (p₁ ∘∙ (p₂ ∘∙ z))) (sym (∘∙-assoc p₃ u η))
          ∙ cong (λ z → p₀ ∘∙ (p₁ ∘∙ z)) (sym (∘∙-assoc p₂ (p₃ ∘∙ u) η))
          ∙ cong (p₀ ∘∙_) (sym (∘∙-assoc p₁ (p₂ ∘∙ (p₃ ∘∙ u)) η))
          ∙ sym (∘∙-assoc p₀ (p₁ ∘∙ (p₂ ∘∙ (p₃ ∘∙ u))) η))

    abstract
      survives : (η : S₊∙ 61 →∙ S₊∙ 60) → Product η → A.Hit X₄ D.a₄ → Conclusion f η
      survives η product hit = T.rec T.squash₁ (λ { (u , v , nz , e) →
        let p = square η u v e in
        T.map (λ { (x , m) → x , down u , L.order x m , product-two f (down u) η , L.live x m ,
          (λ z → nz (L.sees₅ ∣ v ∣₂ (p ∙ z))) ,
          (λ z → L.different x m ∣ v ∣₂ nz (z ∙ sym p)) }) (L.long hit) }) product
