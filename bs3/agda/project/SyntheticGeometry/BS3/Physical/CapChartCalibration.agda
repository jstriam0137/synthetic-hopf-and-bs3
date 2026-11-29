{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SyntheticGeometry.BS3.Physical.CapChartCalibration where

-- The literal face-attachment chart agrees with the previously constructed
-- cap-gluing equivalence, including the whole attaching paths.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Data.Sigma
open import Cubical.Data.Sum using (_⊎_)
import Cubical.HITs.Join as Jn
import Cubical.HITs.Pushout as P
import SyntheticGeometry.Cellular.CapGluing as G
import SyntheticGeometry.BS3.Physical.CapCone as Cone
import SyntheticGeometry.BS3.Physical.CapCells as Cells

private
  variable ℓ : Level
  right-units : {A : Type ℓ} {x y : A} (p : x ≡ y) → p ∙∙ refl ∙∙ refl ≡ p
  right-units p = doubleCompPath-elim p refl refl
    ∙ sym (rUnit (p ∙ refl)) ∙ sym (rUnit p)
  right-unit : {A : Type ℓ} {x y z : A} (p : x ≡ y) (q : y ≡ z)
    → p ∙∙ q ∙∙ refl ≡ p ∙ q
  right-unit p q = doubleCompPath-elim p q refl ∙ sym (rUnit (p ∙ q))

module Chart {ℓ : Level} {S V E : Type ℓ} (l r : E → V) (X D : S → Type ℓ)
  (a b : (s : S) → D s → V ⊎ X s)
  (T : S → Type ℓ) (Z : Type₀)
  (boundary : (s : S) → T s × Z → G.FilteredCaps.Cap.Union l r X D a b s) where
  module Caps = G.FilteredCaps l r X D a b
    using (CapGraph; cap-equator; Equator; filtered-caps; sorted-cap-graph; module Cap; module Whole; module CapFamily)
  module C = Cells.Chart l r X D a b using (read-cap; collapsed-graph; collapse-cap; module Faces)
  module Literal = C.Faces T Z boundary using (attach-chart)
  module Raw = G.FilteredCaps.RawFaces l r X D a b T Z boundary
    using (RawCap; RawTotal; cap-sort; raw-boundary; raw-right; total-sort; raw-polar-chart; module FilteredFaces)
  module FF = Raw.FilteredFaces
    using (Closed; in-closed; world-boundary; Assembled; module Expand; module ClosedFamily)
  module Expanded = Cone.Extend Caps.CapGraph Caps.cap-equator (λ s → T s × Z) T
    (λ s → Caps.Cap.forward s ∘ boundary s) (λ s → fst)
    using (outer-cone; outer-normalization)
  module OldCone = Cone.Family Caps.CapGraph Caps.cap-equator using (cone)
  module ClosedCone = Cone.Family FF.Closed FF.in-closed using (normalization)

  rearrange : FF.Assembled ≃ FF.Expand.Extended
  rearrange = P.pushoutEquiv FF.world-boundary FF.Expand.coproduct-g
    FF.Expand.attach FF.Expand.coproduct-g (idEquiv _)
    (invEquiv Caps.filtered-caps) (idEquiv _)
    (funExt λ z → retEq Caps.filtered-caps (FF.Expand.attach z)) refl

  private
    post-rearrange : FF.Assembled → Jn.join S Caps.Equator
    post-rearrange = Expanded.outer-cone ∘ rearrange .fst
    inject : Caps.CapFamily.Glued → FF.Expand.Extended
    inject = P.inl
    final-inject : Caps.Whole.Filtered → FF.Assembled
    final-inject = P.inl

    rearrange-glue : (w : Σ[ s ∈ S ] (T s × Z))
      → cong post-rearrange (P.push w)
      ≡ cong OldCone.cone (retEq Caps.filtered-caps (FF.Expand.attach w))
    rearrange-glue w = cong-∙∙ Expanded.outer-cone
      (cong inject (retEq Caps.filtered-caps (FF.Expand.attach w))) (P.push w) refl
      ∙ right-units (cong OldCone.cone (retEq Caps.filtered-caps (FF.Expand.attach w)))

    sorted-glue : (s : S) (t : T s) (z : Z)
      → cong (post-rearrange ∘ Raw.total-sort .fst) (P.push (s , t , z))
      ≡ C.collapse-cap s (boundary s (t , z))
    sorted-glue s t z = cong-∙∙ post-rearrange
      (cong final-inject (sym (Caps.sorted-cap-graph s (boundary s (t , z)))))
      (P.push (s , t , z)) refl
      ∙ cong (λ q → cong (OldCone.cone ∘ invEq Caps.filtered-caps)
          (sym (Caps.sorted-cap-graph s (boundary s (t , z)))) ∙∙ q ∙∙ refl)
          (rearrange-glue (s , t , z))
      ∙ right-unit _ _
      ∙ sym (cong-∙ OldCone.cone
          (cong (invEq Caps.filtered-caps) (sym (Caps.sorted-cap-graph s (boundary s (t , z)))))
          (retEq Caps.filtered-caps (FF.Expand.attach (s , t , z))))

  sorted-normalization : (x : Raw.RawTotal)
    → post-rearrange (Raw.total-sort .fst x) ≡ Literal.attach-chart x
  sorted-normalization (P.inl x) = refl
  sorted-normalization (P.inr (s , t)) = refl
  sorted-normalization (P.push (s , t , z) i) j = sorted-glue s t z j i

  normalization : (disks : (s : S) → isContr (Raw.RawCap s)) (x : Raw.RawTotal)
    → Raw.raw-polar-chart disks .fst x ≡ Literal.attach-chart x
  normalization disks x = ClosedCone.normalization
    (λ s → isOfHLevelRespectEquiv 0 (Raw.cap-sort s) (disks s))
    (FF.Expand.forward (rearrange .fst (Raw.total-sort .fst x)))
    ∙ Expanded.outer-normalization (rearrange .fst (Raw.total-sort .fst x))
    ∙ sorted-normalization x
