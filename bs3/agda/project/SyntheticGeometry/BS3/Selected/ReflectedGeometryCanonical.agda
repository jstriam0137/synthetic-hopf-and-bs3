{-# OPTIONS --safe --cubical --guardedness #-}
module SyntheticGeometry.BS3.Selected.ReflectedGeometryCanonical where

-- Canonical scalar normal form of the exact pole calculation.  Both
-- map-unit witnesses are the literal Cubical operations; their higher
-- comparison is MapUnitCoherence, not proof irrelevance.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.Path
import SyntheticGeometry.BS3.Selected.ReflectedPoleGeometryCalculation as Geometry
import SyntheticGeometry.BS3.Selected.ReflectedGeometryUnitWord as Word
import SyntheticGeometry.BS3.Selected.ReflectedSourceUnit as Source
import SyntheticGeometry.BS3.Selected.MapUnitCoherence as Unit

module Construction {ℓX ℓY ℓQ} {X : Type ℓX} {Y : Type ℓY} {Q : Type ℓQ}
  (f : X → Y) (arc : Q → Y) {a b : X} {d : Y}
  (v : Q) (c s : a ≡ b) (source : s ≡ c ∙ refl)
  (outgoing : f b ≡ arc v) (incoming : f a ≡ d) (turn : d ≡ arc v)
  (face : cong f c ∙ outgoing ≡ incoming ∙ turn) where

  module C = Geometry.Construction f arc v c turn
  module P = Source.Reading f c s source outgoing
  h = incoming ∙ turn
  k = congFunct arc (refl {x = v}) refl
  u = cong (cong arc) (rUnit (refl {x = v}))
  module W = Word.Diagram (cong f c) outgoing h face C.move (sym k)

  data′ : C.Data
  data′ .C.Data.outgoing = outgoing
  data′ .C.Data.incoming = incoming
  data′ .C.Data.pair = cong (cong f c ∙_) (sym (rUnit outgoing)) ∙ face

  opaque
    unfolding Geometry.composition
    literal : C.image s source data′ ≡ P.first ∙ P.second ∙ W.rest
    literal = refl

  arc-unit : rUnit refl ∙ sym k ≡ u
  arc-unit = cong (_∙ sym k) (sym (Unit.right-unit arc (refl {x = v})))
    ∙ compPathr-cancel (sym k) u

  simple : cong f s ∙ outgoing ≡ h ∙ C.move
  simple = P.prefix ∙ face ∙ rUnit h ∙ cong (h ∙_) u

  normalize : C.image s source data′ ≡ simple
  normalize = literal
    ∙ assoc P.first P.second W.rest
    ∙ cong (_∙ W.rest) P.factor
    ∙ sym (assoc P.prefix P.unit W.rest)
    ∙ cong (P.prefix ∙_)
      (Word.normalize (cong f c) outgoing h face C.move (sym k))
    ∙ cong (λ v → P.prefix ∙ face ∙ rUnit h ∙ cong (h ∙_) v) arc-unit
