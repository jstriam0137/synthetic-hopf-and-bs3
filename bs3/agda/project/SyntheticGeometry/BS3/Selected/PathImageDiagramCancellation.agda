{-# OPTIONS --safe --cubical --guardedness #-}
module SyntheticGeometry.BS3.Selected.PathImageDiagramCancellation where

open import Cubical.Foundations.Prelude
import SyntheticGeometry.BS3.Selected.PathImageDiagram as P
import SyntheticGeometry.BS3.Selected.PathImageComposition as Compose

Result : (d : P.Pasting)
  → P.Pasting.send d (P.Pasting.source-end d) ≡ P.Pasting.final-end d → Type₀
Result d end = cong (P.Pasting.send d) (P.Pasting.first′ d) ∙ end
  ≡ P.Pasting.sequential d ∙ P.Pasting.direct d ∙ sym (P.Pasting.second′ d) ∙ end

read : (d : P.Pasting)
  (end : P.Pasting.send d (P.Pasting.source-end d) ≡ P.Pasting.final-end d)
  → Result d end
read d end = Compose.mapped-cancel (P.Pasting.send d)
  (P.Pasting.first d) (P.Pasting.first′ d) (P.Pasting.second d) (P.Pasting.second′ d)
  (P.Pasting.sequential d) (P.Pasting.direct d) end
  (P.Pasting.first-beta d) (P.Pasting.second-beta d) (P.Pasting.composition d)
