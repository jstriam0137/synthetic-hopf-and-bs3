{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SyntheticGeometry.BS3.Physical.CapCells where

-- The cap chart with an explicit graph map, cap radii and face-glue
-- readback.  Its equivalence is proved from the actual cap decomposition.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.Path using (compPath→Square)
open import Cubical.Data.Sigma
open import Cubical.Data.Sum using (_⊎_)
import Cubical.HITs.Join as Jn
import Cubical.HITs.Pushout as P
import SyntheticGeometry.Cellular.CapGluing as G
import SyntheticGeometry.BS3.Physical.CapCone as Cone

module Chart {ℓ : Level} {S V E : Type ℓ} (l r : E → V) (X D : S → Type ℓ)
  (a b : (s : S) → D s → V ⊎ X s) where
  module Caps = G.FilteredCaps l r X D a b
    using (Equator; CapGraph; cap-equator; filtered-caps; include-cap-graph;
      sorted-cap-graph; module Cap; module Whole; module CapFamily)
  module Collapsed = Cone.Family Caps.CapGraph Caps.cap-equator using (cone)

  read-equiv : Caps.Whole.Union ≃ Caps.CapFamily.Glued
  read-equiv = compEquiv Caps.Whole.filter-graph (invEquiv Caps.filtered-caps)
  read = read-equiv .fst
  read-cap : (s : S) (x : Caps.Cap.Union s)
    → read (Caps.include-cap-graph s x) ≡ Caps.CapFamily.region s (Caps.Cap.forward s x)
  read-cap s x = cong (invEq Caps.filtered-caps) (sym (Caps.sorted-cap-graph s x))
    ∙ retEq Caps.filtered-caps (Caps.CapFamily.region s (Caps.Cap.forward s x))

  collapsed-graph : Caps.Whole.Union → Jn.join S Caps.Equator
  collapsed-graph = Collapsed.cone ∘ read
  collapse-cap : (s : S) (x : Caps.Cap.Union s)
    → collapsed-graph (Caps.include-cap-graph s x) ≡ Jn.inl s
  collapse-cap s x = cong Collapsed.cone (read-cap s x)

  module Faces (T : S → Type ℓ) (Z : Type₀)
    (boundary : (s : S) → T s × Z → Caps.Cap.Union s) where
    module Raw = G.FilteredCaps.RawFaces l r X D a b T Z boundary using (RawCap; RawTotal; raw-boundary; raw-right; cap-sort)
    module Extension = G.Extend Caps.CapGraph Caps.cap-equator (λ s → T s × Z) T
      (λ s → Caps.Cap.forward s ∘ boundary s) (λ s → fst)
      using (Extended; Expanded; attach; coproduct-g)
    module Outer = Cone.Extend Caps.CapGraph Caps.cap-equator (λ s → T s × Z) T
      (λ s → Caps.Cap.forward s ∘ boundary s) (λ s → fst)
      using (outer-cone; equivalence)

    comparison : Raw.RawTotal ≃ Extension.Extended
    comparison = P.pushoutEquiv Raw.raw-boundary Raw.raw-right
      Extension.attach Extension.coproduct-g (idEquiv _) read-equiv (idEquiv _)
      (funExt λ { (s , z) → read-cap s (boundary s z) }) refl

    attach-chart : Raw.RawTotal → Jn.join S Caps.Equator
    attach-chart (P.inl x) = collapsed-graph x
    attach-chart (P.inr (s , t)) = Jn.inl s
    attach-chart (P.push (s , t , z) i) = collapse-cap s (boundary s (t , z)) i

    private
      inject : Caps.CapFamily.Glued → Extension.Extended
      inject = P.inl

      chart-glue : (s : S) (t : T s) (z : Z)
        → cong (Outer.outer-cone ∘ comparison .fst) (P.push (s , t , z))
          ≡ collapse-cap s (boundary s (t , z))
      chart-glue s t z = cong-∙∙ Outer.outer-cone
        (cong inject (read-cap s (boundary s (t , z)))) (P.push (s , t , z)) refl
        ∙ doubleCompPath-elim (collapse-cap s (boundary s (t , z))) refl refl
        ∙ sym (rUnit (collapse-cap s (boundary s (t , z)) ∙ refl))
        ∙ sym (rUnit (collapse-cap s (boundary s (t , z))))

    chart-normalization : (x : Raw.RawTotal)
      → Outer.outer-cone (comparison .fst x) ≡ attach-chart x
    chart-normalization (P.inl x) = refl
    chart-normalization (P.inr (s , t)) = refl
    chart-normalization (P.push (s , t , z) i) j = chart-glue s t z j i

    attach-equivalence : ((s : S) → isContr (Raw.RawCap s)) → Raw.RawTotal ≃ Jn.join S Caps.Equator
    attach-equivalence disks = attach-chart , subst isEquiv (funExt chart-normalization)
      (compEquiv comparison (Outer.equivalence (λ s → isOfHLevelRespectEquiv 0 (Raw.cap-sort s) (disks s))) .snd)

    module Drawing {ℓY : Level} {Y : Type ℓY} (post : Jn.join S Caps.Equator → Y)
      (f : Caps.Whole.Union → Y) (center : S → Y)
      (radius : (s : S) (z : Caps.Cap.Union s) → f (Caps.include-cap-graph s z) ≡ center s) where
      drawing : Raw.RawTotal → Y
      drawing (P.inl x) = f x
      drawing (P.inr (s , t)) = center s
      drawing (P.push (s , t , z) i) = radius s (boundary s (t , z)) i

      module Comparison (on-graph : (x : Caps.Whole.Union) → f x ≡ post (collapsed-graph x))
        (at-pole : (s : S) → center s ≡ post (Jn.inl s))
        (agrees : (s : S) (z : Caps.Cap.Union s) → radius s z ∙ at-pole s
          ≡ on-graph (Caps.include-cap-graph s z) ∙ cong post (collapse-cap s z)) where
        compare : (x : Raw.RawTotal) → drawing x ≡ post (attach-chart x)
        compare (P.inl x) = on-graph x
        compare (P.inr (s , t)) = at-pole s
        compare (P.push (s , t , z) i) j = compPath→Square (agrees s (boundary s (t , z))) i j
        graph-beta : (x : Caps.Whole.Union) → compare (P.inl x) ≡ on-graph x
        graph-beta x = refl
