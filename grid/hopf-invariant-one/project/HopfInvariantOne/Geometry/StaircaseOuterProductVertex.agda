{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.StaircaseOuterProductVertex where
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.GroupoidLaws using (cong-∙)
open import Cubical.HITs.Pushout.Base using (inr)
open import Cubical.Data.Nat using (ℕ; suc)
import HopfInvariantOne.Geometry.Staircase as Stair
import HopfInvariantOne.Geometry.VerticalStaircase as Down
import HopfInvariantOne.Geometry.SmashStaircase as Grid
import HopfInvariantOne.Geometry.SmashFactorNaturality as Face
import HopfInvariantOne.Geometry.StaircaseLengthTwoCorners as Corner
import HopfInvariantOne.Geometry.StaircaseProductVertexFaces as Faces
open Faces using (flat)

module At (X Y : ℕ → Pointed₀) (f : (i : ℕ) → X (suc i) →∙ X i)
  (g : (j : ℕ) → Y (suc j) →∙ Y j) (i j : ℕ) where
  private
    grid = Grid.smashGrid X Y f g
    module S = Stair.Construction grid using (Stair; first; tail; glue)
    module D = Down.Construction grid using (step)
    module C = Corner.At grid i j using (horizontal; vertical; outer-glue; outer-word; outer-unfold)
    module F = Faces.At X Y f g using (module Basic; module Double)
    open Stair.Grid grid renaming (horizontal to h; vertical to v)
    i₁ = suc i
    i₂ = suc i₁
    j₁ = suc j
    j₂ = suc j₁
    f₀ = h i j₂
    f₁ = h i₁ j₂
    t = v i₂ j₁
    s = v i₂ j
    w = h i₁ j₁
    m = v i₁ j₁
    l = S.first 2 i j
    a = S.tail 1 i j
    b = S.tail 0 i₁ j
    c = S.first 1 i₁ j
    drop = D.step 0 i j ∘∙ D.step 1 i j
  module AtPoint (x : typ (X i₂)) (y : typ (Y j₂)) where
    private
      z : typ (Stair.Grid.D grid i₂ j₂)
      z = inr (x , y)
      module Inner where
        ev = λ (h : Stair.Grid.D grid i₂ j₂ →∙ S.Stair 1 i₁ j) → drop .fst (a .fst (h .fst z))
        p = ∘∙-assoc c m f₁
        q = cong (c ∘∙_) (sym (square i₁ j₁))
        r = sym (∘∙-assoc c w t)
        u = cong (_∘∙ t) (S.glue 0 i₁ j)
        v' = cong (λ k → (b ∘∙ k) ∘∙ t) (∘∙-idʳ s)
        v'' = ∘∙-assoc b s t
        track = p ∙ q ∙ r ∙ u ∙ v' ∙ v''
        qs : cong ev q ≡ refl
        qs = cong (λ e → cong (λ z → drop .fst (a .fst (c .fst z))) (sym e)) (Face.smash-square-core (f i₁) (g j₁) x y)
        us : cong ev u ≡ refl
        us = cong (cong (h i j .fst)) (F.Basic.seam i₁ j x (g j₁ .fst y))
        erases : cong ev track ≡ refl
        erases = cong-∙ ev p (q ∙ r ∙ u ∙ v' ∙ v'') ∙ flat refl (cong-∙ ev q (r ∙ u ∙ v' ∙ v'') ∙ flat qs
          (cong-∙ ev r (u ∙ v' ∙ v'') ∙ flat refl (cong-∙ ev u (v' ∙ v'') ∙ flat us (cong-∙ ev v' v'' ∙ flat refl refl))))
      ev = λ (h : Stair.Grid.D grid i₂ j₂ →∙ S.Stair 2 i j) → drop .fst (h .fst z)
      p = sym (∘∙-assoc l f₀ f₁)
      q = cong (_∘∙ f₁) (S.glue 1 i j)
      r = ∘∙-assoc a (c ∘∙ m) f₁
      u = cong (a ∘∙_) Inner.track
      v' = sym (∘∙-assoc a b C.vertical)
    abstract
      erases : cong ev C.outer-glue ≡ refl
      erases = cong (cong ev) C.outer-unfold ∙ cong-∙ ev p (q ∙ r ∙ u ∙ v') ∙ flat refl
        (cong-∙ ev q (r ∙ u ∙ v') ∙ flat (F.Double.seam i j (f i₁ .fst x) y)
          (cong-∙ ev r (u ∙ v') ∙ flat refl (cong-∙ ev u v' ∙ flat Inner.erases refl)))
