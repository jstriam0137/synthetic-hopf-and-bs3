{-# OPTIONS --safe --cubical --guardedness #-}
module SyntheticGeometry.BS3.Physical.MixedAngularCharts where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.GroupoidLaws
import Cubical.HITs.Join as Jn
import SyntheticGeometry.BS3.Polar.JoinMaps as Maps
import SyntheticGeometry.BS3.Physical.MixedMeridians as Mixed
import SyntheticGeometry.BS3.Physical.MeridianReindexing as Reindex
import SyntheticGeometry.BS3.Physical.TwistMeridians as Twist

-- This is the retained twist equivalence, followed by the chosen inner
-- coordinate change.  Its equatorial rim is recorded explicitly.
module Chart {S Q N U Y : Type} (read : Q → Jn.join N U)
  (change : Jn.join N (Jn.join S U) → Y) where
  chart : Jn.join S Q → Y
  chart x = change (Maps.twist .fst (Jn.join→ (λ s → s) read x))

  radial : (s : S) (z : Q)
    → cong chart (sym (Jn.push s z))
      ≡ cong change (cong (Maps.twist .fst) (sym (Jn.push s (read z))))
  radial s z = refl

module Changed {N A U R : Type} (g : Jn.join A U ≃ R) where
  module T = Twist.Twist {N} {A} {U}

  change : Jn.join N (Jn.join A U) → Jn.join N R
  change = Jn.join→ (λ n → n) (g .fst)

  coordinates : Reindex.Image {N = N} Jn.inr g
  coordinates = Reindex.image Jn.inr g

  include : Jn.join N U → Jn.join N R
  include = Jn.join→ (λ n → n) (λ u → g .fst (Jn.inr u))

  rim : (z : Jn.join N U) → include z ≡ change (T.move (Jn.inr z))
  rim z = Reindex.Image.rim coordinates z ∙ cong change (T.rim z)

  rim-normal : (n : N) → rim (Jn.inl n) ≡ refl
  rim-normal n = cong₂ _∙_
    (Reindex.Image.normal coordinates n)
    (cong (cong change) (T.rim-normal n)) ∙ sym (rUnit refl)

  rim-transverse : (u : U) → rim (Jn.inr u) ≡ refl
  rim-transverse u = cong₂ _∙_
    (Reindex.Image.transverse coordinates u)
    (cong (cong change) (T.rim-transverse u)) ∙ sym (rUnit refl)

  meridian : (a : A) (z : Jn.join N U)
    → rim z ∙ cong change (cong T.move (sym (Jn.push a z)))
      ≡ Mixed.path (λ u → g .fst (Jn.inr u)) (g .fst (Jn.inl a))
        (λ u → cong (g .fst) (sym (Jn.push a u))) z
  meridian a z =
    sym (assoc (Reindex.Image.rim coordinates z) (cong change (T.rim z))
      (cong change (cong T.move (sym (Jn.push a z)))))
    ∙ cong (Reindex.Image.rim coordinates z ∙_)
      (sym (cong-∙ change (T.rim z) (cong T.move (sym (Jn.push a z)))))
    ∙ cong (λ p → Reindex.Image.rim coordinates z ∙ cong change p) (T.meridian a z)
    ∙ Reindex.Image.meridian coordinates (Jn.inl a) (λ u → sym (Jn.push a u)) z

  module Along {Q : Type} (read : Q → Jn.join N U) where
    open Chart read change public using (chart; radial)
    meridian-on-chart : (a : A) (z : Q)
      → rim (read z) ∙ cong chart (sym (Jn.push a z))
        ≡ Mixed.path (λ u → g .fst (Jn.inr u)) (g .fst (Jn.inl a))
          (λ u → cong (g .fst) (sym (Jn.push a u))) (read z)
    meridian-on-chart a z = cong (rim (read z) ∙_) (radial a z)
      ∙ meridian a (read z)

module Axis {N A U D Q : Type} (e : U ≃ D) (read : Q → Jn.join N U) where
  module C = Changed {N = N} (Maps.map-equiv (idEquiv A) e)
  open C public using (change; include; rim; rim-normal; rim-transverse)
  open C.Along read public using (chart; radial)

  axial : (a : A) (z : Q)
    → rim (read z) ∙ cong chart (sym (Jn.push a z))
      ≡ Mixed.path (λ u → Jn.inr (e .fst u)) (Jn.inl a)
        (λ u → sym (Jn.push a (e .fst u))) (read z)
  axial = C.Along.meridian-on-chart read

module Diagonal {N A D Q : Type} (read : Q → Jn.join N A) where
  module C = Changed {N = N} (isoToEquiv (Jn.join-comm {A = D} {B = A}))
  open C public using (change; include; rim; rim-normal; rim-transverse)
  open C.Along read public using (chart; radial)

  diagonal : (d : D) (z : Q)
    → rim (read z) ∙ cong chart (sym (Jn.push d z))
      ≡ Mixed.diagonal d (read z)
  diagonal = C.Along.meridian-on-chart read
