{-# OPTIONS --safe --cubical --guardedness #-}
module SyntheticGeometry.BS3.Selected.PathImageDiagramBuild where

-- Construct the small pasting record with each path supplied once.
-- Rebinding the two geometric readers then changes only their retained
-- beta fields; it does not duplicate a concrete higher diagram scope.
open import Cubical.Foundations.Prelude
import SyntheticGeometry.BS3.Selected.PathImageDiagram as P

build : {S T : Type₀} {s t : S} {x y z : T}
  (f : S → T) (first : s ≡ t) (second : f t ≡ x)
  (sequential : f s ≡ y) (direct : y ≡ x) (tail : x ≡ z)
  → cong f first ∙ second ≡ sequential ∙ direct → P.Pasting
build {S} {T} {s} {t} {x} {y} {z} f first second sequential direct tail proof .P.Pasting.Source = S
build {S} {T} {s} {t} {x} {y} {z} f first second sequential direct tail proof .P.Pasting.Target = T
build {S} {T} {s} {t} {x} {y} {z} f first second sequential direct tail proof .P.Pasting.source-start = s
build {S} {T} {s} {t} {x} {y} {z} f first second sequential direct tail proof .P.Pasting.source-end = t
build {S} {T} {s} {t} {x} {y} {z} f first second sequential direct tail proof .P.Pasting.raw-end = x
build {S} {T} {s} {t} {x} {y} {z} f first second sequential direct tail proof .P.Pasting.composite-end = y
build {S} {T} {s} {t} {x} {y} {z} f first second sequential direct tail proof .P.Pasting.final-end = z
build f first second sequential direct tail proof .P.Pasting.send = f
build f first second sequential direct tail proof .P.Pasting.first = first
build f first second sequential direct tail proof .P.Pasting.first′ = first
build f first second sequential direct tail proof .P.Pasting.second = second
build f first second sequential direct tail proof .P.Pasting.second′ = second
build f first second sequential direct tail proof .P.Pasting.sequential = sequential
build f first second sequential direct tail proof .P.Pasting.direct = direct
build f first second sequential direct tail proof .P.Pasting.tail = tail
build f first second sequential direct tail proof .P.Pasting.first-beta = refl
build f first second sequential direct tail proof .P.Pasting.second-beta = refl
build f first second sequential direct tail proof .P.Pasting.composition = proof

rebind : (d : P.Pasting)
  (first′ : P.Pasting.source-start d ≡ P.Pasting.source-end d)
  (second′ : P.Pasting.send d (P.Pasting.source-end d) ≡ P.Pasting.raw-end d)
  → P.Pasting.first d ≡ first′ → P.Pasting.second d ≡ second′ → P.Pasting
rebind d first′ second′ first-beta second-beta = record d
  { first′ = first′ ; second′ = second′
  ; first-beta = first-beta ; second-beta = second-beta }
