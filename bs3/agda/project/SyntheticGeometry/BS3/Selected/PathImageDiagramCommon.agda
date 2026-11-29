{-# OPTIONS --safe --cubical --guardedness #-}
module SyntheticGeometry.BS3.Selected.PathImageDiagramCommon where

-- Move both exact composition routes to one chosen common endpoint.
-- All calculations take the named complete pasting data as their input.
open import Cubical.Foundations.Prelude
import SyntheticGeometry.BS3.Selected.PathImageDiagram as P
import SyntheticGeometry.BS3.Selected.PathImageDiagramCancellation as C
import SyntheticGeometry.BS3.Selected.SquareImageRouteCancellation as Cancel

module Source (d : P.Pasting) {common : P.Pasting.Target d}
  (gauge : P.Pasting.composite-end d ≡ common) where
  direct : common ≡ P.Pasting.final-end d
  direct = sym gauge ∙ P.Pasting.direct d ∙ P.Pasting.tail d
  comparison : P.Pasting.second′ d ∙ P.Pasting.tail d
    ≡ sym (cong (P.Pasting.send d) (P.Pasting.first′ d))
      ∙ (P.Pasting.sequential d ∙ gauge) ∙ direct
  comparison = Cancel.source (cong (P.Pasting.send d) (P.Pasting.first′ d))
    (P.Pasting.second′ d ∙ P.Pasting.tail d) (P.Pasting.sequential d)
    (P.Pasting.direct d ∙ P.Pasting.tail d) gauge (P.read d)

module Target (d : P.Pasting)
  (ending : P.Pasting.send d (P.Pasting.source-end d) ≡ P.Pasting.final-end d)
  {common : P.Pasting.Target d} (gauge : P.Pasting.composite-end d ≡ common) where
  direct : common ≡ P.Pasting.final-end d
  direct = sym gauge ∙ P.Pasting.direct d ∙ sym (P.Pasting.second′ d) ∙ ending
  comparison : sym (P.Pasting.sequential d ∙ gauge)
    ∙ cong (P.Pasting.send d) (P.Pasting.first′ d) ∙ ending ≡ direct
  comparison = Cancel.target (cong (P.Pasting.send d) (P.Pasting.first′ d) ∙ ending)
    (P.Pasting.sequential d) (P.Pasting.direct d ∙ sym (P.Pasting.second′ d) ∙ ending)
    gauge (C.read d ending)
